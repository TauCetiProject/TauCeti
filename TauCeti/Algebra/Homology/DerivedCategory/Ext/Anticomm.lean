module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.CategoryTheory.Abelian.Exact

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Anticommutativity of `Ext¹` connecting classes in a 3 × 3 diagram

For an abelian category `𝒜` with `Ext` groups, a short exact sequence of endofunctors
`0 → Ψ → Ξ → Φ → 0` (with `Φ`, `Ψ` exact and `Ξ` additive) and a short exact sequence `T` in `𝒜`
produce a 3 × 3 diagram whose row and column extension classes compose in two ways inside `Ext²`.
This file shows that those two composites differ by a sign.

## Main results

* `CategoryTheory.Abelian.Ext.exists_cokernel_map_extClass`: given a short exact sequence `S` and a
  commutative square from `S.f` to a monomorphism `α`, there is a map `S.X₃ ⟶ cokernel α` comparing
  `S.extClass` with the extension class of `0 → A → B → cokernel α → 0`.
* `CategoryTheory.Abelian.Ext.extClass_anticomm`: in the 3 × 3 diagram induced by a short exact
  sequence of functors `0 → Ψ → Ξ → Φ → 0` applied to a short exact sequence `T`, the two
  composites of `Ext¹` classes in `Ext²` satisfy `extClass(Φ T) ∘ extClass(row T.X₁) =
  -(extClass(row T.X₃) ∘ extClass(Ψ T))`.

## Provenance

Extracted and generalized from the functor-cohomology development in `grh-lean`.
-/

public section

namespace CategoryTheory.Abelian.Ext

open CategoryTheory Limits ShortComplex pushout

universe w v u

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasExt.{w} 𝒜]

/-- Given a short exact sequence `S`, a monomorphism `α : A ⟶ B`, and morphisms `a : S.X₁ ⟶ A` and
`b : S.X₂ ⟶ B` with `a ≫ α = S.f ≫ b`, there is a morphism `c : S.X₃ ⟶ cokernel α` commuting with
the quotient maps such that `S.extClass` composed with `mk₀ a` equals `mk₀ c` composed with the
extension class of `0 → A → B → cokernel α → 0`. -/
theorem exists_cokernel_map_extClass {S : ShortComplex 𝒜} (hS : S.ShortExact)
    {A B : 𝒜} (α : A ⟶ B) [Mono α] (a : S.X₁ ⟶ A) (b : S.X₂ ⟶ B)
    (h_square : a ≫ α = S.f ≫ b) :
    ∃ c : S.X₃ ⟶ cokernel α,
      S.g ≫ c = b ≫ cokernel.π α ∧
      hS.extClass.comp (mk₀ a) (add_zero 1) =
        (mk₀ c).comp (ShortExact.mk (exact_cokernel α)).extClass (zero_add 1) := by
  have hS_epi : Epi S.g := hS.epi_g
  obtain ⟨c, hc⟩ := hS.exact.desc' (b ≫ cokernel.π α)
    (by rw [← reassoc_of% h_square, cokernel.condition, Limits.comp_zero])
  exact ⟨c, hc, hS.extClass_naturality ⟨exact_cokernel α⟩ ⟨a, b, c, h_square, hc.symm⟩⟩

/-- Let `0 → Ψ K → Ξ K → Φ K → 0` (with maps `i`, `p`) be short exact for every `K : 𝒜`, where
`Φ` and `Ψ` preserve finite limits and colimits and `Ξ` is additive, and let `T` be a short exact
sequence in `𝒜`. In the 3 × 3 diagram obtained by applying `0 → Ψ → Ξ → Φ → 0` to `T`, the two
composites of `Ext¹` classes from `Φ.obj T.X₃` to `Ψ.obj T.X₁` in `Ext²` differ by a sign. -/
theorem extClass_anticomm {Ψ Ξ Φ : 𝒜 ⥤ 𝒜}
    [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ]
    [Ξ.Additive] {i : Ψ ⟶ Ξ} {p : Ξ ⟶ Φ} {hw_zero : ∀ K : 𝒜, i.app K ≫ p.app K = 0}
    (h_row : ∀ K : 𝒜, ShortExact ⟨i.app K, p.app K, hw_zero K⟩)
    {T : ShortComplex 𝒜} (hT : T.ShortExact) :
    (hT.map_of_exact Φ).extClass.comp (h_row T.X₁).extClass (rfl : 1 + 1 = 2) =
      -(h_row T.X₃).extClass.comp (hT.map_of_exact Ψ).extClass rfl := by
  have h_mono (K : 𝒜) : Mono (i.app K) := (h_row K).mono_f
  have h_epi (K : 𝒜) : Epi (p.app K) := (h_row K).epi_g
  have hT_mono : Mono T.f := hT.mono_f
  let α : Ψ.obj T.X₁ ⟶ Ξ.obj T.X₂ := Ψ.map T.f ≫ i.app T.X₂
  have hα : Mono α := mono_comp _ _
  obtain ⟨u, hu, hu_class⟩ :=
    exists_cokernel_map_extClass (h_row T.X₁) α (𝟙 _) (Ξ.map T.f)
      (by rw [Category.id_comp]; exact i.naturality T.f)
  obtain ⟨v, hv, hv_class⟩ :=
    exists_cokernel_map_extClass (hT.map_of_exact Ψ) α (𝟙 _) (i.app T.X₂) (Category.id_comp α)
  obtain ⟨c, hc, hc_class⟩ :=
    exists_cokernel_map_extClass (h_row T.X₃) (inl v (i.app T.X₃)) v (inr v (i.app T.X₃)) condition
  have h_desc : i.app T.X₂ ≫ (cokernel.π α ≫ pushout.inl v (i.app T.X₃) -
      Ξ.map T.g ≫ pushout.inr v (i.app T.X₃)) = 0 := by
    rw [Preadditive.comp_sub, ← Category.assoc, ← hv, Category.assoc, condition,
      ← Category.assoc, ShortComplex.map_g, i.naturality, Category.assoc, sub_self]
  obtain ⟨b, hb⟩ := (h_row T.X₂).exact.desc' _ h_desc
  have h_left : u ≫ pushout.inl v (i.app T.X₃) = Φ.map T.f ≫ b := by
    rw [← cancel_epi (p.app T.X₁), ← Category.assoc, hu, ← p.naturality_assoc, hb,
      Preadditive.comp_sub, ← Ξ.map_comp_assoc, T.zero, Ξ.map_zero, Limits.zero_comp, sub_zero,
      Category.assoc]
  have h_right : b ≫ cokernel.π (pushout.inl v (i.app T.X₃)) = Φ.map T.g ≫ (-c) := by
    rw [← cancel_epi (p.app T.X₂), ← Category.assoc, hb, Preadditive.sub_comp, Category.assoc,
      cokernel.condition, Limits.comp_zero, zero_sub, Preadditive.comp_neg, Preadditive.comp_neg,
      ← p.naturality_assoc, hc, Category.assoc]
  have h_column : (hT.map_of_exact Φ).extClass.comp (mk₀ u) (add_zero 1) =
      (mk₀ (-c)).comp (ShortExact.mk (exact_cokernel (pushout.inl v (i.app T.X₃)))).extClass
        (zero_add 1) :=
    (hT.map_of_exact Φ).extClass_naturality ⟨exact_cokernel _⟩ ⟨u, b, -c, h_left, h_right⟩
  rw [comp_mk₀_id] at hu_class hv_class
  rw [hu_class, hv_class]
  simp only [← comp_assoc_of_second_deg_zero, h_column, hc_class, mk₀_neg, Abelian.Ext.neg_comp]

end CategoryTheory.Abelian.Ext

end
