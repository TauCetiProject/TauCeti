/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Index
public import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.Coset.Card
import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# Inverting a double coset

Inversion is an anti-automorphism of a group, so it carries the double coset `Γ₁ g Γ₂` to
`Γ₂ g⁻¹ Γ₁`: the flanking subgroups are exchanged and the element is inverted. This file records
that, as a set identity, in membership form, and as a bijection between the double coset spaces.

Exchanging the flanking subgroups is what makes inversion useful for comparing the two sides of a
double coset: it turns a right-coset decomposition into a left-coset one, which is how a count
indexed by right cosets is matched with one indexed by left cosets.

## Main definitions

* `DoubleCoset.quotientInvEquiv`: the bijection `Γ₁ \ G / Γ₂ ≃ Γ₂ \ G / Γ₁`,
  `Γ₁ g Γ₂ ↦ Γ₂ g⁻¹ Γ₁`, induced by inversion.

## Main results

* `DoubleCoset.doubleCoset_inv`: as sets, `(Γ₁ g Γ₂)⁻¹ = Γ₂ g⁻¹ Γ₁`.
* `DoubleCoset.inv_mem_doubleCoset_inv_iff`: its membership form.
* `DoubleCoset.inv_mem_doubleCoset_of_mul_subset`: if `D = K g K` has finite image
  in `G ⧸ K` and satisfies `D² ⊆ K ∪ D`, inverses stay in `D`.
* `DoubleCoset.indicator_doubleCoset_inv_map`: precomposing the indicator of `Γ₁ g Γ₂` with
  inversion and postcomposing with a zero- and one-preserving map yields the indicator of
  `Γ₂ g⁻¹ Γ₁`. The star specialization is `DoubleCoset.indicator_doubleCoset_star_inv`.
* `Subgroup.exists_map_inv_eq_mul_mul_of_mem_doubleCoset`: if an endomorphism `τ` of `G` maps `K`
  into `K` and inverts `t`, then `τ g⁻¹ ∈ K g K` for every `g ∈ K t K`.
* `Subgroup.relIndex_conjAct_inv_eq_of_inv_mem_doubleCoset`: `K g⁻¹ K` and `K g K` contain
  equally many left cosets of `K` if an automorphism `τ` of `G` satisfies `τ g⁻¹ ∈ K g K` for all
  `g`.
-/

public section

open Subgroup

open scoped Pointwise

namespace DoubleCoset

variable {G : Type*} [Group G]

/-- **Inverting a double coset exchanges its flanking subgroups.** As sets,
`(Γ₁ g Γ₂)⁻¹ = Γ₂ g⁻¹ Γ₁`. -/
@[simp]
lemma doubleCoset_inv (Γ₁ Γ₂ : Subgroup G) (g : G) :
    (doubleCoset g (Γ₁ : Set G) Γ₂)⁻¹ = doubleCoset g⁻¹ (Γ₂ : Set G) Γ₁ := by
  rw [doubleCoset, doubleCoset, mul_inv_rev, mul_inv_rev, Set.inv_singleton, inv_coe_set,
    inv_coe_set, ← mul_assoc]

/-- **Inverting a double coset exchanges its flanking subgroups**: `x ∈ Γ₁ g Γ₂` if and only if
`x⁻¹ ∈ Γ₂ g⁻¹ Γ₁`. The membership form of `doubleCoset_inv`.

Not `@[simp]`, unlike `doubleCoset_inv`: `mem_doubleCoset_iff_mk_mem_orbit` already rewrites
membership in a double coset to membership in a `MulAction.orbit`, so this left-hand side is not
in simp normal form and `simpNF` rejects it. Apply it by name. -/
lemma inv_mem_doubleCoset_inv_iff {Γ₁ Γ₂ : Subgroup G} {g x : G} :
    x⁻¹ ∈ doubleCoset g⁻¹ (Γ₂ : Set G) Γ₁ ↔ x ∈ doubleCoset g (Γ₁ : Set G) Γ₂ := by
  rw [← doubleCoset_inv, Set.mem_inv, inv_inv]

/-- Suppose `D = K g K` has finite image in `G ⧸ K` and satisfies
`D² ⊆ K ∪ D`. The inverse of each element of `D` belongs to `D`. -/
theorem inv_mem_doubleCoset_of_mul_subset {K : Subgroup G} {g : G}
    (hfin : (QuotientGroup.mk '' doubleCoset g K K : Set (G ⧸ K)).Finite)
    (hmul : doubleCoset g K K * doubleCoset g K K ⊆ (K : Set G) ∪ doubleCoset g K K)
    {a : G} (ha : a ∈ doubleCoset g K K) : a⁻¹ ∈ doubleCoset g K K := by
  let S := insert ((1 : G) : G ⧸ K) (QuotientGroup.mk '' doubleCoset g K K)
  have hS : S.Finite := hfin.insert ((1 : G) : G ⧸ K)
  have hmap : Set.MapsTo (a • ·) S S := by
    intro q hq
    rcases Set.mem_insert_iff.mp hq with he | ⟨x, hx, rfl⟩
    · simp only [he, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
      exact Set.mem_insert_of_mem _ ⟨a, ha, rfl⟩
    simp only [MulAction.Quotient.smul_mk, smul_eq_mul]
    rcases hmul (Set.mul_mem_mul ha hx) with hk | hd
    · exact Set.mem_insert_iff.mpr (Or.inl (QuotientGroup.mk_eq_one_iff.mpr hk))
    · exact Set.mem_insert_of_mem _ ⟨a * x, hd, rfl⟩
  have hbij := (hS.injOn_iff_bijOn_of_mapsTo hmap).mp (MulAction.injective a).injOn
  obtain ⟨q, hq, he⟩ := hbij.surjOn (Set.mem_insert ((1 : G) : G ⧸ K) _)
  rw [smul_eq_iff_eq_inv_smul, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one] at he
  rw [he] at hq
  rcases Set.mem_insert_iff.mp hq with hk | hd
  · have hi : a⁻¹ ∈ K := QuotientGroup.mk_eq_one_iff.mp hk
    simpa only [mul_inv_cancel_left] using mul_mem_doubleCoset_of_mem_right ha (K.mul_mem hi hi)
  exact (mk_mem_image_iff_of_forall_mul_mem (W := K) (K := doubleCoset g K K)
    (fun _ hx _ hy ↦ mul_mem_doubleCoset_of_mem_right hx hy)).mp hd

/-- Inversion followed by a zero- and one-preserving coefficient map sends the indicator of
`Γ₁ g Γ₂` to the indicator of `Γ₂ g⁻¹ Γ₁`. -/
theorem indicator_doubleCoset_inv_map {A B : Type*} [Zero A] [One A] [Zero B] [One B]
    (Γ₁ Γ₂ : Subgroup G) (g : G) (f : A → B) (h₀ : f 0 = 0) (h₁ : f 1 = 1) :
    (fun x ↦ f ((doubleCoset g (Γ₁ : Set G) Γ₂).indicator (1 : G → A) x⁻¹)) =
      (doubleCoset g⁻¹ (Γ₂ : Set G) Γ₁).indicator (1 : G → B) := by
  classical
  funext x
  have hmem := inv_mem_doubleCoset_inv_iff (Γ₁ := Γ₁) (Γ₂ := Γ₂) (g := g) (x := x⁻¹)
  rw [inv_inv] at hmem
  simp only [Set.indicator_apply, Pi.one_apply, ← hmem, apply_ite f, h₀, h₁]

/-- The conjugate-inversion of the indicator function of a double coset `Γ₁ g Γ₂`, valued in a
star semiring `A`, is the indicator function of the double coset `Γ₂ g⁻¹ Γ₁`: inversion exchanges
the flanking subgroups. -/
theorem indicator_doubleCoset_star_inv {A : Type*} [Semiring A] [StarRing A]
    (Γ₁ Γ₂ : Subgroup G) (g : G) :
    (fun x ↦ star ((doubleCoset g (Γ₁ : Set G) Γ₂).indicator (1 : G → A) x⁻¹)) =
      (doubleCoset g⁻¹ (Γ₂ : Set G) Γ₁).indicator (1 : G → A) :=
  indicator_doubleCoset_inv_map Γ₁ Γ₂ g star (star_zero A) (star_one A)

/-- **Inversion exchanges the two double coset spaces.** The double cosets `Γ₁ \ G / Γ₂`
correspond to the double cosets `Γ₂ \ G / Γ₁` by `Γ₁ g Γ₂ ↦ Γ₂ g⁻¹ Γ₁`. -/
def quotientInvEquiv (Γ₁ Γ₂ : Subgroup G) :
    Quotient (Γ₁ : Set G) Γ₂ ≃ Quotient (Γ₂ : Set G) Γ₁ :=
  _root_.Quotient.congr (Equiv.inv G) fun a b => by
    simp only [Equiv.inv_apply, rel_iff]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨y⁻¹, inv_mem hy, x⁻¹, inv_mem hx, by simp [mul_assoc]⟩
    · rintro ⟨x, hx, y, hy, h⟩
      refine ⟨y⁻¹, inv_mem hy, x⁻¹, inv_mem hx, ?_⟩
      rw [← inv_inv b, h]
      simp [mul_assoc]

/-- Inversion sends the double coset `Γ₁ g Γ₂` to `Γ₂ g⁻¹ Γ₁`. -/
@[simp]
theorem quotientInvEquiv_mk (Γ₁ Γ₂ : Subgroup G) (g : G) :
    quotientInvEquiv Γ₁ Γ₂ (mk Γ₁ Γ₂ g) = mk Γ₂ Γ₁ g⁻¹ :=
  -- `Quotient.congr` applies the underlying equivalence to a representative.
  (rfl)

end DoubleCoset

/-- **The double coset condition of Gelfand's trick from a Cartan decomposition.** If an
endomorphism `τ` of `G` maps `K` into `K` and inverts `t`, then `τ g⁻¹ ∈ K g K` for every
`g ∈ K t K`. So the condition holds for every `g` in `G` if `G = K T K` and `τ` inverts the elements
of `T`. -/
theorem Subgroup.exists_map_inv_eq_mul_mul_of_mem_doubleCoset {G : Type*} [Group G]
    {K : Subgroup G} {τ : G →* G} (hK : ∀ k ∈ K, τ k ∈ K) {t : G} (ht : τ t = t⁻¹) {g : G}
    (hg : g ∈ DoubleCoset.doubleCoset t (K : Set G) K) :
    ∃ a ∈ K, ∃ b ∈ K, τ g⁻¹ = a * g * b := by
  obtain ⟨x, hx, y, hy, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
  refine ⟨τ y⁻¹ * x⁻¹, mul_mem (hK _ (inv_mem hy)) (inv_mem hx), y⁻¹ * τ x⁻¹,
    mul_mem (inv_mem hy) (hK _ (inv_mem hx)), ?_⟩
  simp [ht, mul_assoc]

/-- If an automorphism `τ` of `G` satisfies `τ g⁻¹ ∈ K g K` for all `g`, as in Gelfand's trick, then
`K g⁻¹ K` and `K g K` contain equally many left cosets of `K`:
`[K : K ∩ g⁻¹ K g] = [K : K ∩ g K g⁻¹]`. -/
theorem Subgroup.relIndex_conjAct_inv_eq_of_inv_mem_doubleCoset {G : Type*} [Group G]
    {K : Subgroup G} (τ : G ≃* G) (hτ : ∀ g : G, ∃ a ∈ K, ∃ b ∈ K, τ g⁻¹ = a * g * b) (g : G) :
    (ConjAct.toConjAct g⁻¹ • K).relIndex K = (ConjAct.toConjAct g • K).relIndex K := by
  have hK : K.map (τ : G →* G) = K := K.map_eq_self_of_inv_mem_doubleCoset τ τ.surjective hτ
  have hself {k : G} (hk : k ∈ K) : ConjAct.toConjAct k • K = K :=
    conjAct_pointwise_smul_eq_self (le_normalizer hk)
  obtain ⟨a, ha, b, hb, h⟩ := hτ g
  have hmap : (ConjAct.toConjAct g⁻¹ • K).map (τ : G →* G) =
      ConjAct.toConjAct (τ g⁻¹) • K.map (τ : G →* G) := by
    rw [conjAct_smul_eq_map, map_map_conj, ← conjAct_smul_eq_map, MonoidHom.coe_ofClass]
  rw [← relIndex_map_map_of_injective (f := (τ : G →* G)) _ _ τ.injective, hmap, hK, h,
    map_mul, map_mul, mul_smul, mul_smul, hself hb]
  nth_rw 2 [← hself ha]
  exact relIndex_pointwise_smul _ _ _
