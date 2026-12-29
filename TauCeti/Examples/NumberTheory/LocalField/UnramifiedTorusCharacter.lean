/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Torus.Character
import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower
import TauCeti.Algebra.HopfAlgebra.GroupLike.FiniteGeneration

/-!
# Examples of unramified characters of unramified tori

Let `T` be a torus over a nonarchimedean local field `E` that splits over the completion `Breve E`
of the maximal unramified extension, with group of characters `X` over `Breve E`. These examples
compute the group `Y` of Frobenius-fixed cocharacters and the unramified characters of `T(E)`.

* If `T` is split, then `Y` is the group of all cocharacters. For a split torus of rank one, the
  unramified characters are the characters `t ↦ a ^ v(χ(t))` of the multiplicative group of `E`.
* If Frobenius acts on `X` by inversion, as for the norm-one torus of the unramified quadratic
  extension, then `Y` is trivial, `T(E)` consists of compact elements, and the only unramified
  character is the trivial one.
* If `X` is `ℤ²` and Frobenius exchanges the two coordinates, as for the Weil restriction of `𝔾ₘ`
  from the unramified quadratic extension, then `Y` is the diagonal of `ℤ²`, and the group of
  unramified characters with values in `Aˣ` is `Aˣ`.
-/

public section

open TauCeti.MultiplicativeType ValuativeRel WithConv
open scoped TensorProduct TauCeti.PointTopology

namespace TauCeti.MaxUnramifiedCompletion

/-! ### Fixed cocharacters of a diagonalizable group -/

section Fixed

variable {k L H : Type*} [CommRing k] [CommRing L] [Algebra k L] [CommRing H]
  [HopfAlgebra k H]

/-- A cocharacter is determined by its pairings with generators of the character group. -/
theorem cocharacter_ext {S : Set (CharacterGroup k L H)} (hS : Subgroup.closure S = ⊤)
    {l l' : Multiplicative (CocharacterGroup k L H)}
    (h : ∀ χ ∈ S, l.toAdd (.ofMul χ) = l'.toAdd (.ofMul χ)) : l = l' :=
  Multiplicative.toAdd.injective <| LinearMap.ext fun χ ↦ congrArg Multiplicative.toAdd <|
    DFunLike.congr_fun (MonoidHom.eq_of_eqOn_dense
      (f := AddMonoidHom.toMultiplicativeRight l.toAdd.toAddMonoidHom)
      (g := AddMonoidHom.toMultiplicativeRight l'.toAdd.toAddMonoidHom) hS
      fun χ hχ ↦ congrArg Multiplicative.ofAdd (h χ hχ)) χ.toMul

variable (c : CharacterGroup k L H ≃* Multiplicative ℤ × Multiplicative ℤ)

/-- The two coordinate characters generate the character group. -/
theorem closure_coordinate_eq_top :
    Subgroup.closure {c.symm (.ofAdd 1, 1), c.symm (1, .ofAdd 1)} = ⊤ := by
  refine (Subgroup.eq_top_iff' _).mpr fun χ ↦ Subgroup.mem_closure_pair.mpr
    ⟨(c χ).1.toAdd, (c χ).2.toAdd, c.injective ?_⟩
  ext <;> simp [← ofAdd_zsmul]

variable {σ : L ≃ₐ[k] L} (hc : ∀ χ, c (σ • χ) = (c χ).swap)

include hc

/-- If `σ` exchanges the two coordinates of the character group `ℤ²`, the fixed cocharacters are
those on the diagonal. -/
theorem mem_fixedCocharacters_iff_of_swap {l : Multiplicative (CocharacterGroup k L H)} :
    l ∈ fixedCocharacters H σ ↔
      l.toAdd (.ofMul (c.symm (.ofAdd 1, 1))) = l.toAdd (.ofMul (c.symm (1, .ofAdd 1))) := by
  have h₀ : σ • c.symm (.ofAdd 1, 1) = c.symm (1, .ofAdd 1) := c.injective (by simp [hc])
  have h₁ : σ • c.symm (1, .ofAdd 1) = c.symm (.ofAdd 1, 1) := c.injective (by simp [hc])
  refine ⟨fun h ↦ ?_, fun h ↦ mem_fixedCocharacters_iff.mpr ?_⟩
  · rw [← h₁, mem_fixedCocharacters_iff_forall.mp h]
  · refine congrArg Multiplicative.toAdd (cocharacter_ext (closure_coordinate_eq_top c)
      (l := .ofAdd (cocharacterAut H σ l.toAdd)) ?_)
    have h₀' : σ⁻¹ • c.symm (.ofAdd 1, 1) = c.symm (1, .ofAdd 1) := by rw [← h₁, inv_smul_smul]
    have h₁' : σ⁻¹ • c.symm (1, .ofAdd 1) = c.symm (.ofAdd 1, 1) := by rw [← h₀, inv_smul_smul]
    rintro _ (rfl | rfl)
    · simp [h₀', h]
    · simp [h₁', h]

/-- If `σ` exchanges the two coordinates of the character group `ℤ²`, the group of fixed
cocharacters is infinite cyclic. -/
theorem nonempty_fixedCocharacters_mulEquiv_of_swap :
    Nonempty (fixedCocharacters H σ ≃* Multiplicative ℤ) := by
  let e : fixedCocharacters H σ →* Multiplicative ℤ :=
    { toFun l := .ofAdd ((l : Multiplicative (CocharacterGroup k L H)).toAdd
        (.ofMul (c.symm (.ofAdd 1, 1))))
      map_one' := by simp
      map_mul' _ _ := by simp }
  refine ⟨MulEquiv.ofBijective e ⟨(injective_iff_map_eq_one e).mpr fun l hl ↦ ?_, fun n ↦ ?_⟩⟩
  · replace hl := congrArg Multiplicative.toAdd hl
    have hl' := (mem_fixedCocharacters_iff_of_swap c hc).mp l.property
    refine Subtype.ext (cocharacter_ext (closure_coordinate_eq_top c) ?_)
    rintro _ (rfl | rfl)
    · simpa [e] using hl
    · simpa [e, ← hl'] using hl
  · -- The diagonal cocharacter with both coordinates `n`.
    let f : CharacterGroup k L H →* Multiplicative ℤ :=
      ((zpowGroupHom n.toAdd).comp (MonoidHom.fst _ _ * MonoidHom.snd _ _)).comp c.toMonoidHom
    exact ⟨⟨.ofAdd (MonoidHom.toAdditiveLeft f).toIntLinearMap,
      (mem_fixedCocharacters_iff_of_swap c hc).mpr (by simp [f])⟩, by simp [e, f, ← ofAdd_zsmul]⟩

end Fixed

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {H : Type*} [CommRing H] [HopfAlgebra E H]
  [Coalgebra.IsCocomm E H] {A : Type*} [CommRing A]

/-! ### Split tori -/

example (h : SplitsOver E E H) : fixedCocharacters H (frobenius E) = ⊤ :=
  fixedCocharacters_eq_top_of_smul_eq
    (GroupLike.smul_eq_self_of_span_eq_top h (frobenius E).commutes)

-- A split torus of rank one: the character `χ`, defined over `E`, generates the characters.
example (hsplit : SplitsOver E (Breve E) H) (χ : GroupLike E H)
    (hχ : Subgroup.closure {(groupLikeBaseChange χ : CharacterGroup E (Breve E) H)} = ⊤)
    (l : fixedCocharacters H (frobenius E))
    (hl : (l : Multiplicative (CocharacterGroup E (Breve E) H)).toAdd
      (.ofMul (groupLikeBaseChange χ)) = 1)
    (s : WithConv (MonoidAlgebra A (fixedCocharacters H (frobenius E)) →ₐ[A] A))
    (t : WithConv (H →ₐ[E] E)) :
    (torusUnramifiedCharactersEquiv hsplit s : WithConv (H →ₐ[E] E) →* Aˣ) t =
      DiagonalizableGroup.pointsMulEquiv s l ^
        (normalizedValuation E (χ.characterValue E t)).toAdd := by
  have h : torusValuation hsplit t = l ^ (normalizedValuation E (χ.characterValue E t)).toAdd :=
    Subtype.ext <| cocharacter_ext hχ <| by
      rintro _ rfl
      rw [toAdd_torusValuation_groupLikeBaseChange]
      simp [hl]
  rw [torusUnramifiedCharactersEquiv_apply_apply, h, map_zpow]

/-! ### Frobenius acting by inversion -/

section Inversion

variable (hsplit : SplitsOver E (Breve E) H)
  (hinv : ∀ χ : CharacterGroup E (Breve E) H, frobenius E • χ = χ⁻¹)

include hinv

omit [Coalgebra.IsCocomm E H] in
/-- If Frobenius acts on the characters by inversion, all rational points have trivial
valuation. -/
theorem torusValuation_eq_one_of_smul_eq_inv (t : WithConv (H →ₐ[E] E)) :
    torusValuation hsplit t = 1 :=
  Subtype.ext <| Subgroup.mem_bot.mp <|
    (fixedCocharacters_eq_bot_of_smul_eq_inv hinv).le (torusValuation hsplit t).property

include hsplit

example : compactElements (WithConv (H →ₐ[E] E)) = ⊤ := by
  rw [compactElements_eq_ker_torusValuation hsplit]
  exact eq_top_iff.mpr fun t _ ↦ torusValuation_eq_one_of_smul_eq_inv hsplit hinv t

example : torusUnramifiedCharacters E H Aˣ = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).mpr fun _ hθ ↦ MonoidHom.ext fun t ↦
    apply_eq_one_of_mem_torusUnramifiedCharacters hsplit hθ
      (torusValuation_eq_one_of_smul_eq_inv hsplit hinv t)

end Inversion

/-! ### Frobenius exchanging two characters -/

-- An unramified character is given by one unit.
example (hsplit : SplitsOver E (Breve E) H)
    (c : CharacterGroup E (Breve E) H ≃* Multiplicative ℤ × Multiplicative ℤ)
    (hc : ∀ χ, c (frobenius E • χ) = (c χ).swap) :
    Nonempty (torusUnramifiedCharacters E H Aˣ ≃* Aˣ) :=
  (nonempty_fixedCocharacters_mulEquiv_of_swap c hc).map fun e ↦
    (torusUnramifiedCharactersEquiv (R := A) hsplit).symm.trans <|
      DiagonalizableGroup.pointsMulEquiv.trans <|
        e.monoidHomCongrLeft.trans (zpowersMulHom Aˣ).symm

/-! ### Unramified tori -/

-- For an unramified torus `T`, the compact elements of `T(E)` form an open subgroup.
example {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] {T : TorusCommHopfAlgCat E} (hT : T.IsUnramified) :
    IsOpen (compactElements (WithConv (T.obj.obj →ₐ[E] E)) :
      Set (WithConv (T.obj.obj →ₐ[E] E))) := by
  have : Algebra.FiniteType E T.obj.obj := T.obj.property
  have : Group.FG (CharacterGroup E (Breve E) T.obj.obj) :=
    GroupLike.fg_of_finiteType_of_groupLikeSetSpan_eq_top _ _ inferInstance
      (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mpr hT.splitsOver_breve)
  rw [compactElements_eq_ker_torusValuation hT.splitsOver_breve]
  exact isOpen_ker_torusValuation hT.splitsOver_breve

end TauCeti.MaxUnramifiedCompletion
