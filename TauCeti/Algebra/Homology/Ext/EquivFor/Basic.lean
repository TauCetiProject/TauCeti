/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.Algebra.Homology.Ext.Total
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
import TauCeti.Algebra.Homology.Ext.Map.NatTrans
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Morphisms inducing bijections on Ext with fixed coefficients

Let `F` be an object of an abelian category.

* `CategoryTheory.IsExtEquivFor F α`: a morphism `α : X' ⟶ X` is an *equivalence for `F`* if
  precomposition with `α` is bijective on `Extⁿ(-, F)` for every `n`; in degree `0`, every
  morphism `X' ⟶ F` extends uniquely along `α` (`CategoryTheory.IsExtEquivFor.bijective_precomp`).
  Such morphisms compose and
  satisfy two out of three, and the first map of a short exact sequence is an equivalence for `F`
  exactly when `Ext*(-, F)` vanishes on the third term
  (`CategoryTheory.isExtEquivFor_iff_of_shortExact`). A morphism between objects with vanishing
  `Ext*(-, F)` is an equivalence for `F` (`CategoryTheory.isExtEquivFor_of_subsingleton`).
* `CategoryTheory.IsExtEquivForBelow F n α`: the truncation of this notion below degree `n`, with
  the corresponding statements for composites and short exact sequences
  (`CategoryTheory.isExtEquivForBelow_iff_of_shortExact`).
* The objects on which `Ext*(-, F)` vanishes form a closed class
  (`CategoryTheory.isClosedClass_forall_subsingleton_ext`, for
  `CategoryTheory.ObjectProperty.IsClosedClass`).
* For a monomorphism `g` and an exact functor `Φ` with `Ext*(Φ (cokernel g), F) = 0`, the image
  `Φ.map g` is an equivalence for `F` (`CategoryTheory.isExtEquivFor_map_of_mono`).
* For a natural transformation `τ : 𝟭 ⟶ G` to an exact functor and retractions `r_K`, `r_M` of
  `τ_K` and `τ_M`, every class `T ∈ Extⁿ(K, M)` satisfies `r_K ≫ T = G T ≫ r_M` when `τ_K` is an
  equivalence for `M` (`CategoryTheory.Abelian.Ext.mk₀_comp_eq_mapExactFunctor_comp_mk₀`).

The statements about short exact sequences are read off the contravariant long exact Ext
sequence.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, files
  `src/Lib/Cohomology/Etale/Basic.lean` (declarations `New.Variety.IsCohomEquiv`,
  `New.Variety.IsCohomEquiv.of_isIso`, `New.Variety.IsCohomEquiv.comp_iff`),
  `src/Lib/Cohomology/Etale/BijectiveComparisons.lean` (`New.Variety.IsClosedClass`) and
  `src/Lib/General/Algebra/LongExactSequences.lean` (`New.Variety.isCohomEquiv_iff_subsingleton`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. The statements are adapted from these declarations
  and stated for an arbitrary abelian category. `Abelian.Ext.mk₀_comp_eq_mapExactFunctor_comp_mk₀`
  abstracts the proof of `New.Variety.TorsionCoeff.tateAction_comm` in
  `src/Lib/Cohomology/ProjectiveLine/ChernClass.lean`, as in leanprover-community/riemann-hypothesis
  at `bc0e48a9c6`.
-/

public section

open CategoryTheory Limits Abelian

universe t

namespace CategoryTheory

/-! ### Equivalences for a coefficient object -/

section IsExtEquivFor

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasExt.{t} 𝒜] (F : 𝒜)

/-- A morphism `α : X' ⟶ X` is an *equivalence for* `F` if precomposition with `α` is a bijection
`Extⁿ(X, F) ⟶ Extⁿ(X', F)` for every `n`. -/
def IsExtEquivFor {X X' : 𝒜} (α : X' ⟶ X) : Prop :=
  ∀ n : ℕ, Function.Bijective ((Ext.mk₀ α).precomp F (zero_add n))

variable {F} {X X' X'' : 𝒜}

/-- An equivalence `α` for `F` induces a bijection on `Extⁿ(-, F)` in every degree `n`. -/
lemma IsExtEquivFor.bijective {α : X' ⟶ X} (h : IsExtEquivFor F α) (n : ℕ) :
    Function.Bijective ((Ext.mk₀ α).precomp F (zero_add n)) :=
  h n

/-- An equivalence `α : X' ⟶ X` for `F` induces a bijection `(X ⟶ F) → (X' ⟶ F)`, `g ↦ α ≫ g`,
the bijection on `Ext⁰(-, F)` read through `Ext.mk₀`. -/
lemma IsExtEquivFor.bijective_precomp {α : X' ⟶ X} (h : IsExtEquivFor.{t} F α) :
    Function.Bijective fun g : X ⟶ F ↦ α ≫ g := by
  have key : Ext.mk₀.{t} ∘ (fun g : X ⟶ F ↦ α ≫ g) =
      (Ext.mk₀ α).precomp F (zero_add 0) ∘ Ext.mk₀ := funext fun g ↦ by
    simp [Ext.precomp, Ext.bilinearComp_apply_apply]
  rw [← (Ext.mk₀_bijective.{t} X' F).of_comp_iff', key]
  exact (h.bijective 0).comp (Ext.mk₀_bijective X F)

/-- A morphism `α` is an `Ext`-equivalence for `F` if and only if precomposition with `Ext.mk₀ α`
is bijective in every degree. -/
lemma isExtEquivFor_iff (α : X' ⟶ X) :
    IsExtEquivFor.{t} F α ↔ ∀ n : ℕ, Function.Bijective ((Ext.mk₀ α).precomp F (zero_add n)) :=
  Iff.rfl

/-- A morphism `α` is an `Ext`-equivalence for `F` if and only if left multiplication by
`TotalExt.mk₀ α` is bijective on `TotalExt (-, F)`. -/
lemma isExtEquivFor_iff_bijective_totalExt_mk₀_comp (α : X' ⟶ X) :
    IsExtEquivFor.{t} F α ↔
      Function.Bijective (TotalExt.comp (Z := F) (TotalExt.mk₀.{t} α)) := by
  rw [TotalExt.coe_mk₀_comp, Function.Bijective, DirectSum.map_injective,
    DirectSum.map_surjective, ← forall_and, isExtEquivFor_iff]
  rfl

/-- An isomorphism is an equivalence for every coefficient object. -/
lemma isExtEquivFor_of_isIso (α : X' ⟶ X) [IsIso α] : IsExtEquivFor F α := fun n ↦ by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨(Ext.mk₀ (inv α)).precomp F (zero_add n), fun x ↦ ?_, fun x ↦ ?_⟩ <;>
  simp only [Ext.precomp, Ext.bilinearComp_apply_apply,
    Ext.mk₀_comp_mk₀_assoc, IsIso.inv_hom_id, IsIso.hom_inv_id, Ext.mk₀_id_comp]

/-- A morphism between objects whose `Ext` groups into `F` all vanish is an equivalence for `F`. -/
lemma isExtEquivFor_of_subsingleton (α : X' ⟶ X) (hX : ∀ n, Subsingleton (Ext.{t} X F n))
    (hX' : ∀ n, Subsingleton (Ext.{t} X' F n)) : IsExtEquivFor F α :=
  (isExtEquivFor_iff α).2 fun n ↦ ⟨fun _ _ _ ↦ (hX n).elim _ _, fun _ ↦ ⟨0, (hX' n).elim _ _⟩⟩

/-- Equivalences for `F` compose. -/
lemma IsExtEquivFor.comp {α' : X'' ⟶ X'} {α : X' ⟶ X} (h' : IsExtEquivFor F α')
    (h : IsExtEquivFor F α) : IsExtEquivFor F (α' ≫ α) := fun n ↦ by
  rw [Ext.precomp_mk₀_comp]
  exact (h' n).comp (h n)

/-- If `α'` is an equivalence for `F`, then `α' ≫ α` is one exactly when `α` is. -/
lemma IsExtEquivFor.comp_iff_right {α' : X'' ⟶ X'} (h' : IsExtEquivFor F α') (α : X' ⟶ X) :
    IsExtEquivFor F (α' ≫ α) ↔ IsExtEquivFor F α :=
  forall_congr' fun n ↦ by rw [Ext.precomp_mk₀_comp]; exact (h' n).of_comp_iff' _

/-- If `α` is an equivalence for `F`, then `α' ≫ α` is one exactly when `α'` is. -/
lemma IsExtEquivFor.comp_iff_left (α' : X'' ⟶ X') {α : X' ⟶ X} (h : IsExtEquivFor F α) :
    IsExtEquivFor F (α' ≫ α) ↔ IsExtEquivFor F α' :=
  forall_congr' fun n ↦ by rw [Ext.precomp_mk₀_comp]; exact Function.Bijective.of_comp_iff _ (h n)

variable {S : ShortComplex 𝒜}

/-- If `Ext*(S.X₃, F)` vanishes, the first map of the short exact sequence `S` is an equivalence
for `F`, by the long exact sequence in the first variable. -/
private lemma isExtEquivFor_of_shortExact (hS : S.ShortExact)
    (h : ∀ n, Subsingleton (Ext.{t} S.X₃ F n)) : IsExtEquivFor F S.f := fun n ↦ by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₂ hS F x hx
    rw [Subsingleton.elim z 0, Ext.comp_zero]
  · exact Ext.contravariant_sequence_exact₁ hS F x (add_comm 1 n) (Subsingleton.elim _ _)

/-- If the first map of the short exact sequence `S` is an equivalence for `F`, then
`Ext*(S.X₃, F)` vanishes: precomposition with `S.g` is then injective, and its composite with the
bijective precomposition with `S.f` is zero. -/
private lemma subsingleton_ext_of_isExtEquivFor (hS : S.ShortExact) (h : IsExtEquivFor F S.f)
    (n : ℕ) : Subsingleton (Ext.{t} S.X₃ F n) := by
  have hinj := hS.precomp_mk₀_g_injective F (n := n) fun m _ ↦ (h m).2
  refine ⟨fun x x' ↦ hinj ((h n).1 ?_)⟩
  simp [Ext.mk₀_comp_mk₀_assoc, S.zero]

/-- The first map of a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` is an equivalence for `F`
exactly when `Extⁿ(X₃, F)` vanishes for every `n`. -/
lemma isExtEquivFor_iff_of_shortExact (hS : S.ShortExact) :
    IsExtEquivFor F S.f ↔ ∀ n, Subsingleton (Ext.{t} S.X₃ F n) :=
  ⟨subsingleton_ext_of_isExtEquivFor hS, isExtEquivFor_of_shortExact hS⟩

/-- If `Ext*(S.X₁, F)` vanishes, the second map of the short exact sequence `S` is an equivalence
for `F`, by the long exact sequence in the first variable. -/
lemma isExtEquivFor_g_of_shortExact (hS : S.ShortExact)
    (h : ∀ n, Subsingleton (Ext.{t} S.X₁ F n)) : IsExtEquivFor F S.g := fun n ↦
  ⟨hS.precomp_mk₀_g_injective F fun m _ _ ↦ ⟨0, @Subsingleton.elim _ (h m) _ _⟩,
    fun x ↦ Ext.contravariant_sequence_exact₂ hS F x (@Subsingleton.elim _ (h n) _ _)⟩

/-- If `Ext*(kernel α, F)` and `Ext*(cokernel α, F)` both vanish, then `α` is an
`Ext`-equivalence for `F`. -/
lemma isExtEquivFor_of_subsingleton_ext_kernel_cokernel {X Y : 𝒜} (α : X ⟶ Y)
    (hK : ∀ n, Subsingleton (Ext.{t} (kernel α) F n))
    (hC : ∀ n, Subsingleton (Ext.{t} (cokernel α) F n)) :
    IsExtEquivFor F α := by
  have hK' (n : ℕ) : Subsingleton (Ext.{t} (kernel (factorThruImage α)) F n) := by
    have := hK n
    exact ((isExtEquivFor_of_isIso (kernelFactorThruImage α).inv).bijective n).injective
      |>.subsingleton
  have h₁ : IsExtEquivFor F (factorThruImage α) :=
    isExtEquivFor_g_of_shortExact (TauCeti.kernelSequence_shortExact (factorThruImage α)) hK'
  have h₂ : IsExtEquivFor F (Limits.image.ι α) :=
    (isExtEquivFor_iff_of_shortExact (ShortComplex.shortExact_image_ι_cokernel_π α)).mpr hC
  rw [← Limits.image.fac α]
  exact h₁.comp h₂

/-- The objects `X` with `Extⁿ(X, F) = 0` for every `n` form a closed class. -/
instance isClosedClass_forall_subsingleton_ext :
    ObjectProperty.IsClosedClass fun X : 𝒜 ↦ ∀ n, Subsingleton (Ext.{t} X F n) where
  prop_of_isZero hX n := TauCeti.subsingleton_ext_of_isZero_left hX F n
  prop_X₂_iff_prop_X₃ {S} hS h₁ := by
    have hb := isExtEquivFor_g_of_shortExact hS h₁
    exact forall_congr' fun n ↦ ⟨fun _ ↦ (hb n).1.subsingleton,
      fun _ ↦ (Equiv.ofBijective _ (hb n)).symm.subsingleton⟩

/-- Let `τ : 𝟭 ⟶ G` be a natural transformation to an exact functor, and `r_K`, `r_M` retractions
of `τ_K` and `τ_M`. If `τ_K` is an equivalence for `M`, every class `T ∈ Extⁿ(K, M)` commutes with
the retractions: `r_K` followed by `T` is `G T` followed by `r_M`. -/
theorem Abelian.Ext.mk₀_comp_eq_mapExactFunctor_comp_mk₀ {G : 𝒜 ⥤ 𝒜} [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (τ : 𝟭 𝒜 ⟶ G) {K M : 𝒜}
    (hK : IsExtEquivFor.{t} M (τ.app K)) {rK : G.obj K ⟶ K} (hrK : τ.app K ≫ rK = 𝟙 K)
    {rM : G.obj M ⟶ M} (hrM : τ.app M ≫ rM = 𝟙 M) {n : ℕ} (T : Ext.{t} K M n) :
    (mk₀ rK).comp T (zero_add n) = (T.mapExactFunctor G).comp (mk₀ rM) (add_zero n) := by
  -- Precomposition with `τ_K` is injective, and sends both sides to `T`.
  apply (hK.bijective n).1
  simp only [precomp, bilinearComp_apply_apply]
  rw [mk₀_comp_mk₀_assoc, hrK, ← mapExactFunctor_comp_mk₀_comp, mk₀_comp_mk₀, hrM]
  simp

end IsExtEquivFor

/-! ### Equivalences below a degree -/

section IsExtEquivForBelow

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasExt.{t} 𝒜] (F : 𝒜)

/-- A morphism `α : X' ⟶ X` is an *equivalence for* `F` *below degree* `n` if precomposition with
`α` is injective on `Extᵏ(-, F)` for `k < n` and surjective for `k + 1 < n`. For `n > 0` this
asks for bijectivity in every degree below `n - 1` and for injectivity in degree `n - 1`, where
surjectivity is not required; for `n = 0` the condition is vacuous
(`CategoryTheory.isExtEquivForBelow_zero`). For the first map `α` of a short exact
sequence `0 ⟶ X' ⟶ X ⟶ X'' ⟶ 0`, this is exactly what the long exact sequence gives when
`Extᵏ(X'', F)` vanishes for `k < n` (`CategoryTheory.isExtEquivForBelow_iff_of_shortExact`). -/
def IsExtEquivForBelow (n : ℕ) {X X' : 𝒜} (α : X' ⟶ X) : Prop :=
  (∀ k < n, Function.Injective ((Ext.mk₀ α).precomp F (zero_add k))) ∧
    ∀ k, k + 1 < n → Function.Surjective ((Ext.mk₀ α).precomp F (zero_add k))

variable {F} {n : ℕ} {X X' X'' : 𝒜}

/-- Unfolding `CategoryTheory.IsExtEquivForBelow`. -/
lemma isExtEquivForBelow_iff (α : X' ⟶ X) :
    IsExtEquivForBelow.{t} F n α ↔
      (∀ k < n, Function.Injective ((Ext.mk₀ α).precomp F (zero_add k))) ∧
        ∀ k, k + 1 < n → Function.Surjective ((Ext.mk₀ α).precomp F (zero_add k)) :=
  Iff.rfl

/-- Every morphism is an equivalence for `F` below degree `0`. -/
@[simp]
lemma isExtEquivForBelow_zero (α : X' ⟶ X) : IsExtEquivForBelow.{t} F 0 α :=
  ⟨fun k hk ↦ absurd hk k.not_lt_zero, fun k hk ↦ absurd hk (by lia)⟩

/-- An equivalence for `F` below degree `n` is one below every smaller degree. -/
lemma IsExtEquivForBelow.of_le {m : ℕ} {α : X' ⟶ X} (h : IsExtEquivForBelow F n α) (hm : m ≤ n) :
    IsExtEquivForBelow F m α :=
  ⟨fun k hk ↦ h.1 k (by lia), fun k hk ↦ h.2 k (by lia)⟩

/-- An equivalence for `F` is an equivalence for `F` below every degree. -/
lemma IsExtEquivFor.isExtEquivForBelow {α : X' ⟶ X} (h : IsExtEquivFor F α) :
    IsExtEquivForBelow F n α :=
  ⟨fun k _ ↦ (h.bijective k).1, fun k _ ↦ (h.bijective k).2⟩

/-- A morphism is an equivalence for `F` exactly when it is one below every degree. -/
lemma isExtEquivFor_iff_forall_isExtEquivForBelow (α : X' ⟶ X) :
    IsExtEquivFor.{t} F α ↔ ∀ n, IsExtEquivForBelow F n α :=
  ⟨fun h _ ↦ h.isExtEquivForBelow,
    fun h k ↦ ⟨(h (k + 2)).1 k (by lia), (h (k + 2)).2 k (by lia)⟩⟩

/-- An isomorphism is an equivalence below every degree for every coefficient object. -/
lemma isExtEquivForBelow_of_isIso (α : X' ⟶ X) [IsIso α] : IsExtEquivForBelow F n α :=
  (isExtEquivFor_of_isIso α).isExtEquivForBelow

/-- Equivalences for `F` below degree `n` compose. -/
lemma IsExtEquivForBelow.comp {α' : X'' ⟶ X'} {α : X' ⟶ X} (h' : IsExtEquivForBelow F n α')
    (h : IsExtEquivForBelow F n α) : IsExtEquivForBelow F n (α' ≫ α) := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩ <;> rw [Ext.precomp_mk₀_comp]
  exacts [(h'.1 k hk).comp (h.1 k hk), (h'.2 k hk).comp (h.2 k hk)]

/-- If `α'` is an equivalence for `F` below degree `n`, then `α' ≫ α` is one exactly when `α`
is. -/
lemma IsExtEquivForBelow.comp_iff_right {α' : X'' ⟶ X'} (h' : IsExtEquivForBelow F n α')
    (α : X' ⟶ X) : IsExtEquivForBelow F n (α' ≫ α) ↔ IsExtEquivForBelow F n α := by
  refine ⟨fun h ↦ ⟨fun k hk ↦ ?_, fun k hk x ↦ ?_⟩, h'.comp⟩
  · have hinj := h.1 k hk
    rw [Ext.precomp_mk₀_comp] at hinj
    exact hinj.of_comp
  · -- correct a preimage of the pull-back of `x` along the composite by the injectivity of `α'`
    obtain ⟨z, hz⟩ := h.2 k hk ((Ext.mk₀ α').precomp F (zero_add k) x)
    refine ⟨z, h'.1 k (by lia) ?_⟩
    rw [← hz, Ext.precomp_mk₀_comp, Function.comp_apply]

/-- The first map of a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` is an equivalence for `F`
below degree `n` exactly when `Extᵏ(X₃, F)` vanishes for `k < n`. -/
lemma isExtEquivForBelow_iff_of_shortExact {S : ShortComplex 𝒜} (hS : S.ShortExact) :
    IsExtEquivForBelow F n S.f ↔ ∀ k < n, Subsingleton (Ext.{t} S.X₃ F k) := by
  refine ⟨fun h k hk ↦ ?_, fun h ↦ ⟨fun k hk ↦ (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_,
    fun k hk x ↦ ?_⟩⟩
  · -- pull-back along `S.g` is injective, and its composite with pull-back along `S.f` is zero
    have hinj := hS.precomp_mk₀_g_injective F (n := k) fun m hm ↦ h.2 m (by lia)
    refine ⟨fun x x' ↦ hinj (h.1 k hk ?_)⟩
    simp [Ext.mk₀_comp_mk₀_assoc, S.zero]
  · obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₂ hS F x hx
    rw [@Subsingleton.elim _ (h k hk) z 0, Ext.comp_zero]
  · exact Ext.contravariant_sequence_exact₁ hS F x (add_comm 1 k)
      (@Subsingleton.elim _ (h (k + 1) hk) _ _)

end IsExtEquivForBelow

/-- For any monomorphism `g` and exact functor `Φ` with `Ext*(Φ (cokernel g), G) = 0` (in every
degree, including `Hom`), `Φ.map g` is an `Ext`-equivalence for `G`. -/
theorem isExtEquivFor_map_of_mono {𝒜 ℬ : Type*} [Category* 𝒜] [Abelian 𝒜] [Category* ℬ]
    [Abelian ℬ] [HasExt.{t} ℬ] {M N : 𝒜} (g : M ⟶ N) [Mono g] (Φ : 𝒜 ⥤ ℬ) [Φ.PreservesZeroMorphisms]
    [Limits.PreservesFiniteLimits Φ] [Limits.PreservesFiniteColimits Φ] {G : ℬ}
    (hg : ∀ n : ℕ, Subsingleton (Ext.{t} (Φ.obj (Limits.cokernel g)) G n)) :
    IsExtEquivFor.{t} G (Φ.map g) :=
  (isExtEquivFor_iff_of_shortExact
    ((ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel g)).map_of_exact Φ)).mpr hg

end CategoryTheory
