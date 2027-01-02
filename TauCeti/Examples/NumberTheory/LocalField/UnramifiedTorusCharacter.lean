/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Torus.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Torus.Character
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower
import TauCeti.NumberTheory.LocalField.MultiplicativeType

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
* If Frobenius exchanges the two members of a basis of `X`, as for the Weil restriction of `𝔾ₘ`
  from the unramified quadratic extension, then `Y` is infinite cyclic, and the group of unramified
  characters with values in `Aˣ` is `Aˣ`.
-/

public section

open TauCeti.MultiplicativeType ValuativeRel WithConv
open scoped TensorProduct TauCeti.PointTopology

namespace TauCeti.MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {H : Type*} [CommRing H] [HopfAlgebra E H]
  {A : Type*} [CommRing A]

/-! ### Split tori -/

example (h : SplitsOver E E H) : fixedCocharacters H (frobenius E) = ⊤ :=
  fixedCocharacters_eq_top_of_smul_eq_self
    (GroupLike.smul_eq_self_of_span_eq_top h (frobenius E).commutes)

-- A split torus of rank one: the character `χ`, defined over `E`, generates the characters.
example (hsplit : SplitsOver E (Breve E) H) (χ : GroupLike E H)
    (hχ : Subgroup.closure {(groupLikeBaseChange χ : CharacterGroup E (Breve E) H)} = ⊤)
    (l : fixedCocharacters H (frobenius E))
    (hl : (l : Multiplicative (CocharacterGroup E (Breve E) H)).toAdd
      (.ofMul (groupLikeBaseChange χ)) = 1)
    (s : WithConv (MonoidAlgebra A (fixedCocharacters H (frobenius E)) →ₐ[A] A))
    (t : WithConv (H →ₐ[E] E)) :
    (torusUnramifiedCharactersEquiv (E := E) hsplit (fun _ ↦ rfl) s :
        WithConv (H →ₐ[E] E) →* Aˣ) t =
      DiagonalizableGroup.pointsMulEquiv s l ^ (characterValuation E H E t χ).toAdd := by
  have h : torusValuation hsplit (fun _ ↦ rfl) t = l ^ (characterValuation E H E t χ).toAdd :=
    Subtype.ext <| intDual_eq_of_eqOn_dense (X := CharacterGroup E (Breve E) H) hχ <| by
      rintro _ rfl
      simp [hl]
  rw [torusUnramifiedCharactersEquiv_apply_apply, h, map_zpow]

/-! ### Frobenius acting by inversion -/

section Inversion

variable (hsplit : SplitsOver E (Breve E) H)
  (hinv : ∀ χ : CharacterGroup E (Breve E) H, frobenius E • χ = χ⁻¹)

include hinv hsplit

example : generatedByCompactSubgroups (WithConv (H →ₐ[E] E)) = ⊤ := by
  rw [generatedByCompactSubgroups_eq_ker_torusValuation hsplit (fun _ ↦ rfl)]
  exact eq_top_iff.mpr fun t _ ↦ torusValuation_eq_one_of_smul_eq_inv hsplit (fun _ ↦ rfl) hinv t

example : unramifiedCharacters (WithConv (H →ₐ[E] E)) Aˣ = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).mpr fun _ hθ ↦ MonoidHom.ext fun t ↦
    apply_eq_one_of_mem_unramifiedCharacters_of_torusValuation_eq_one hsplit (fun _ ↦ rfl) hθ
      (torusValuation_eq_one_of_smul_eq_inv hsplit (fun _ ↦ rfl) hinv t)

end Inversion

/-! ### Frobenius exchanging two characters -/

/-- The `ℤ`-module structure of the commutative group of characters over `Breve E`. Instance search
does not find it through `Additive.addCommGroup`. -/
noncomputable local instance : Module ℤ (Additive (CharacterGroup E (Breve E) H)) :=
  AddCommGroup.toIntModule (Additive (CharacterGroup E (Breve E) H))

-- An unramified character is given by one unit.
noncomputable example (hsplit : SplitsOver E (Breve E) H)
    (b : Module.Basis (Fin 2) ℤ (Additive (CharacterGroup E (Breve E) H)))
    (h₀ : frobenius E • (b 0).toMul = (b 1).toMul) (h₁ : frobenius E • (b 1).toMul = (b 0).toMul) :
    unramifiedCharacters (WithConv (H →ₐ[E] E)) Aˣ ≃* Aˣ :=
  have hswap : (Equiv.swap (0 : Fin 2) 1).IsCycleOn Set.univ := by
    rw [show (Set.univ : Set (Fin 2)) = {0, 1} by ext i; fin_cases i <;> simp]
    exact Equiv.Perm.isCycleOn_swap
  (torusUnramifiedCharactersEquiv (R := A) hsplit (fun _ ↦ rfl)).symm.trans <|
    DiagonalizableGroup.pointsMulEquiv.trans <|
      (b.fixedCocharactersMulEquivOfIsCycleOn hswap (by simp [Fin.forall_fin_two, h₀, h₁])
        0).monoidHomCongrLeft.trans (zpowersMulHom Aˣ).symm

/-! ### Unramified tori -/

-- For an unramified torus `T`, the compact elements of `T(E)` form an open subgroup.
example {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] {T : TorusCommHopfAlgCat E} (hT : T.IsUnramified) :
    IsOpen (generatedByCompactSubgroups (WithConv (T.obj.obj →ₐ[E] E)) :
      Set (WithConv (T.obj.obj →ₐ[E] E))) :=
  have : Algebra.FiniteType E T.obj.obj := T.obj.property
  isOpen_generatedByCompactSubgroups_of_splitsOver hT.splitsOver_breve

end TauCeti.MaxUnramifiedCompletion
