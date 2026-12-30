/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Products.Fan
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.Frobenius.Partial.Clopen

/-!
# Partial Frobenius maps of a product of several schemes

Let `k` be a finite field with `q` elements, and let `P` be a product over `k` of a family of
`k`-schemes `X i`. The `q`-power Frobenius maps of the factors act on `P` independently of each
other: a tuple `n` of natural numbers acts by the product of the maps `Frob_{X i} ^ n i`. This is a
monoid homomorphism `AlgebraicGeometry.Scheme.partialFrobeniusPi` from the monoid of tuples to the
endomorphisms of `P`. The tuple which is `1` at `i` and `0` elsewhere acts by the `i`-th partial
Frobenius of `P`, and the constant tuple `1` by the `q`-power Frobenius of `P`.

The product is given by a limit fan `c` in `Over (Spec k)`, and the monoid of tuples is
`ι → Multiplicative ℕ`, so that a tuple with entries `n i` is `fun i ↦ .ofAdd (n i)`. If one factor
`X i₀` is split off, `P = X i₀ ×_k Y` with `Y` the product of the others, and the partial Frobenius
maps `Frob × id` and `id × Frob` of this product are given by the tuple which is `1` at `i₀` and `0`
elsewhere, and by the tuple which is `0` at `i₀` and `1` elsewhere.

## Main definitions

* `AlgebraicGeometry.Scheme.partialFrobeniusPi`: the action of tuples of natural numbers on a
  product of schemes over a finite field.

## Main results

* `AlgebraicGeometry.Scheme.partialFrobeniusPi_naturality`: the actions are compatible with
  morphisms of products which lie over morphisms of the factors, also when factors are left out.
* `AlgebraicGeometry.Scheme.isPullback_proj_lift_left`: the product with one factor split off.
* `AlgebraicGeometry.Scheme.eq_empty_or_eq_univ_of_partialFrobeniusPi_preimage_eq_self`: an open and
  closed subset of a product of finitely many connected schemes is empty or everything if it is
  stable under all partial Frobenius maps.

## References

* V. G. Drinfeld, *Moduli varieties of `F`-sheaves*, Funct. Anal. Appl. 21 (1987), 107–122.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  (ha : Nat.card k = p ^ a) {ι : Type*} {X : ι → Over (Spec (.of k))} {c : Fan X} (hc : IsLimit c)

/-- **The partial Frobenius maps of a product.** For a product of schemes `X i` over a finite field
`k` with `q = p ^ a` elements, the tuple `n` acts on the factor `X i` by the `n i`-th power of its
`q`-power Frobenius. -/
noncomputable def partialFrobeniusPi : (ι → Multiplicative ℕ) →* End c.pt :=
  (Fan.IsLimit.piEnd hc).comp
    (MonoidHom.piMap fun i ↦ powersHom _ (.of (qPowerFrobeniusOver k a ha (X i))))

/-- On the factor `X i`, the tuple `n` acts by the `n i`-th power of the `q`-power Frobenius. -/
@[reassoc (attr := simp)]
theorem partialFrobeniusPi_proj (n : ι → Multiplicative ℕ) (i : ι) :
    (partialFrobeniusPi ha hc n).asHom ≫ c.proj i =
      c.proj i ≫ (End.of (qPowerFrobeniusOver k a ha (X i)) ^ (n i).toAdd).asHom :=
  Fan.IsLimit.piEnd_apply_asHom_proj hc _ i

/-- The constant tuple `m` acts on a product by the `m`-th power of its `q`-power Frobenius. -/
theorem partialFrobeniusPi_const (m : Multiplicative ℕ) :
    (partialFrobeniusPi ha hc fun _ ↦ m).asHom =
      (End.of (qPowerFrobeniusOver k a ha c.pt) ^ m.toAdd).asHom :=
  Fan.IsLimit.hom_ext hc _ _ fun i ↦ by
    rw [partialFrobeniusPi_proj, comp_qPowerFrobeniusOver_pow]

/-- The constant tuple `1` acts on a product by its `q`-power Frobenius. -/
@[simp]
theorem partialFrobeniusPi_const_ofAdd_one :
    (partialFrobeniusPi ha hc fun _ ↦ .ofAdd 1).asHom = qPowerFrobeniusOver k a ha c.pt := by
  rw [partialFrobeniusPi_const, toAdd_ofAdd, pow_one]

/-- **Naturality of the partial Frobenius maps.** Let `v` be a morphism from a product of schemes
`X i` to a product of schemes `Y j`, given by an index `s j` and a morphism `u j : X (s j) ⟶ Y j`
for each `j`. The action of a tuple `n` on the source is compatible with the action of the
tuple `n ∘ s` on the target. -/
@[reassoc]
theorem partialFrobeniusPi_naturality {κ : Type*} {Y : κ → Over (Spec (.of k))} {d : Fan Y}
    (hd : IsLimit d) {v : c.pt ⟶ d.pt} (s : κ → ι) (u : ∀ j, X (s j) ⟶ Y j)
    (hv : ∀ j, v ≫ d.proj j = c.proj (s j) ≫ u j) (n : ι → Multiplicative ℕ) :
    (partialFrobeniusPi ha hc n).asHom ≫ v = v ≫ (partialFrobeniusPi ha hd (n ∘ s)).asHom :=
  Fan.IsLimit.piEnd_naturality hc hd s hv fun _ ↦ (comp_qPowerFrobeniusOver_pow ..).symm

/-- The action of tuples on a product is compatible with the projection to the product of a family
of factors `X (s j)`: a tuple `n` acts there by `n ∘ s`. -/
@[reassoc]
theorem partialFrobeniusPi_comp_lift {κ : Type*} (s : κ → ι) {c' : Fan fun j ↦ X (s j)}
    (hc' : IsLimit c') (n : ι → Multiplicative ℕ) :
    (partialFrobeniusPi ha hc n).asHom ≫ Fan.IsLimit.lift hc' (fun j ↦ c.proj (s j)) =
      Fan.IsLimit.lift hc' (fun j ↦ c.proj (s j)) ≫ (partialFrobeniusPi ha hc' (n ∘ s)).asHom :=
  partialFrobeniusPi_naturality ha hc hc' s (fun _ ↦ 𝟙 _) (fun _ ↦ by simp) n

section SplitAt

variable (i₀ : ι) {c' : Fan fun i : {i // i ≠ i₀} ↦ X i} (hc' : IsLimit c')

include hc in
/-- **Splitting off a factor.** The scheme underlying a product of schemes `X i` over `k` is the
fibre product over `k` of the factor `X i₀` and of a product `c'` of the other factors. -/
theorem isPullback_proj_lift_left :
    IsPullback (c.proj i₀).left (Fan.IsLimit.lift hc' fun i ↦ c.proj i).left (X i₀).hom
      c'.pt.hom := by
  classical exact Over.isPullback_of_binaryFan_isLimit _ (Fan.IsLimit.splitAt hc i₀ hc')

variable [DecidableEq ι]

/-- If the factor `X i₀` is split off from a product, the tuple which is `1` at `i₀` and `0`
elsewhere acts by the partial Frobenius in the factor `X i₀`. -/
theorem partialFrobeniusPi_mulSingle_ofAdd_one_left :
    (partialFrobeniusPi ha hc (Pi.mulSingle i₀ (.ofAdd 1))).asHom.left =
      partialFrobenius (isPullback_proj_lift_left hc i₀ hc').flip ha := by
  apply (isPullback_proj_lift_left hc i₀ hc').hom_ext
  · rw [partialFrobenius_snd, ← Over.comp_left, partialFrobeniusPi_proj]
    simp
  · rw [partialFrobenius_fst, ← Over.comp_left]
    congr 1
    refine Fan.IsLimit.hom_ext hc' _ _ fun i ↦ ?_
    simp [Pi.mulSingle_eq_of_ne i.property]

/-- If the factor `X i₀` is split off from a product, the tuple which is `0` at `i₀` and `1`
elsewhere acts by the partial Frobenius in the product of the other factors. -/
theorem partialFrobeniusPi_update_one_left :
    (partialFrobeniusPi ha hc (Function.update (fun _ ↦ .ofAdd 1) i₀ 1)).asHom.left =
      partialFrobenius (isPullback_proj_lift_left hc i₀ hc') ha := by
  apply (isPullback_proj_lift_left hc i₀ hc').hom_ext
  · rw [partialFrobenius_fst, ← Over.comp_left, partialFrobeniusPi_proj]
    simp
  · rw [partialFrobenius_snd, ← Over.comp_left, ← qPowerFrobeniusOver_left, ← Over.comp_left]
    congr 1
    refine Fan.IsLimit.hom_ext hc' _ _ fun i ↦ ?_
    simp [Function.update_of_ne i.property, comp_qPowerFrobeniusOver]

/-- The partial Frobenius in a factor other than `X i₀` is compatible with the projection to the
product of the factors other than `X i₀`. -/
@[reassoc]
theorem partialFrobeniusPi_mulSingle_comp_lift (i : {i // i ≠ i₀}) (m : Multiplicative ℕ) :
    (partialFrobeniusPi ha hc (Pi.mulSingle i.val m)).asHom ≫
        Fan.IsLimit.lift hc' (fun i ↦ c.proj i) =
      Fan.IsLimit.lift hc' (fun i ↦ c.proj i) ≫
        (partialFrobeniusPi ha hc' (Pi.mulSingle i m)).asHom := by
  have h : (Pi.mulSingle i.val m : ι → Multiplicative ℕ) ∘ Subtype.val = Pi.mulSingle i m :=
    Function.update_comp_eq_of_injective _ Subtype.val_injective i m
  rw [partialFrobeniusPi_comp_lift ha hc Subtype.val hc', h]

end SplitAt

include hc in
/-- The product of the empty family of schemes over `k` is `Spec k`. -/
theorem isIso_hom_of_isLimit_fan_of_isEmpty [IsEmpty ι] : IsIso c.pt.hom := by
  let e := (isLimitEquivIsTerminalOfIsEmpty _ c hc).uniqueUpToIso Over.mkIdTerminal
  have he : e.hom.left = c.pt.hom := by simpa using Over.w e.hom
  exact he ▸ inferInstance

/-- **The quotient of a product by its partial Frobenius maps is connected.** An open and closed
subset of a product of finitely many connected schemes over a finite field is empty or everything
if it is stable under the partial Frobenius map of every factor. -/
theorem eq_empty_or_eq_univ_of_partialFrobeniusPi_preimage_eq_self [Finite ι] [DecidableEq ι]
    [∀ i, PreconnectedSpace (X i).left] {W : Set c.pt.left} (hW : IsClopen W)
    (hφ : ∀ i, (partialFrobeniusPi ha hc (Pi.mulSingle i (.ofAdd 1))).asHom.left ⁻¹' W = W) :
    W = ∅ ∨ W = Set.univ := by
  induction hn : Nat.card ι using Nat.strong_induction_on generalizing ι with
  | ind n ih =>
    subst hn
    obtain _ | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty ι
    · have := isIso_hom_of_isLimit_fan_of_isEmpty hc
      have : Subsingleton c.pt.left := c.pt.hom.homeomorph.subsingleton
      exact W.eq_empty_or_nonempty.imp_right Subsingleton.eq_univ_of_nonempty
    have := Over.ConstructProducts.over_finiteProducts_of_finiteWidePullbacks (B := Spec (.of k))
    obtain ⟨c', ⟨hc'⟩⟩ : ∃ c' : Fan fun i : {i // i ≠ i₀} ↦ X i, Nonempty (IsLimit c') :=
      ⟨_, ⟨productIsProduct _⟩⟩
    have h := isPullback_proj_lift_left hc i₀ hc'
    obtain hX | hX := isEmpty_or_nonempty (X i₀).left
    · exact .inl (Set.eq_empty_of_forall_notMem fun z _ ↦ hX.false ((c.proj i₀).left z))
    -- `W` is the preimage of an open and closed subset `W₀` of the product of the other factors.
    obtain ⟨W₀, hW₀, rfl⟩ := (isClopen_and_partialFrobenius_preimage_eq_self_iff h.flip ha).mp
      ⟨hW, partialFrobeniusPi_mulSingle_ofAdd_one_left ha hc i₀ hc' ▸ hφ i₀⟩
    have : Surjective (Fan.IsLimit.lift hc' fun i ↦ c.proj i).left :=
      MorphismProperty.of_isPullback h inferInstance
    refine (ih _ (Finite.card_subtype_lt (x := i₀) (by simp)) hc' hW₀
      (fun i ↦ this.surj.preimage_injective ?_) rfl).imp ?_ ?_
    · refine Eq.trans ?_ (hφ i)
      ext z
      exact iff_of_eq
        congr(($(partialFrobeniusPi_mulSingle_comp_lift ha hc i₀ hc' i _).left z) ∈ W₀).symm
    · rintro rfl; simp
    · rintro rfl; simp

end AlgebraicGeometry.Scheme
