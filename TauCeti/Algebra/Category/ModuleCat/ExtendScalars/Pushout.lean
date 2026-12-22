/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Extension of scalars along pushout squares

For a pushout square `S → X`, `S → Y`, `Pm : X → P`, `Y → P` of commutative rings and a `Y`-module
`M`, the `X`-modules `X ⊗_S M` and `P ⊗_Y M` are isomorphic by `x ⊗ m ↦ Pm(x) ⊗ m` (Mathlib's
`Algebra.IsPushout.cancelBaseChange`). `ModuleCat.isIso_of_isPushout_of_one_tmul` states that any
morphism of `X`-modules between them sending `1 ⊗ m` to `1 ⊗ m` is an isomorphism, in the form used
for base change of the module pseudofunctor.
-/

public section

universe u

open CategoryTheory
open scoped ChangeOfRings TensorProduct

namespace ModuleCat

variable {S X Y P : Type u} [CommRing S] [CommRing X] [CommRing Y] [CommRing P]
  (F : S →+* X) (G : S →+* Y) (Pm : X →+* P) (Q : Y →+* P)

/-- Let `S → X`, `S → Y`, `X → P`, `Y → P` be a pushout square of commutative rings and `M` a
`Y`-module. A morphism of `X`-modules `X ⊗_S M ⟶ P ⊗_Y M` sending `1 ⊗ m` to `1 ⊗ m` is an
isomorphism: it agrees with `Algebra.IsPushout.cancelBaseChange`. -/
theorem isIso_of_isPushout_of_one_tmul
    (h : IsPushout (CommRingCat.ofHom F) (CommRingCat.ofHom G) (CommRingCat.ofHom Pm)
      (CommRingCat.ofHom Q)) (M : ModuleCat.{u} Y)
    (φ : (extendScalars F).obj ((restrictScalars G).obj M) ⟶
      (restrictScalars Pm).obj ((extendScalars Q).obj M))
    (hφ : ∀ m : M, φ ((1 : X) ⊗ₜ[S, F] (show (restrictScalars G).obj M from m)) =
      (show (restrictScalars Pm).obj ((extendScalars Q).obj M) from (1 : P) ⊗ₜ[Y, Q] m)) :
    IsIso φ := by
  have hw : Pm.comp F = Q.comp G := congrArg CommRingCat.Hom.hom h.w
  let _ : Algebra S X := F.toAlgebra
  let _ : Algebra S Y := G.toAlgebra
  let _ : Algebra X P := Pm.toAlgebra
  let _ : Algebra Y P := Q.toAlgebra
  let _ : Algebra S P := (Pm.comp F).toAlgebra
  have : IsScalarTower S X P := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : IsScalarTower S Y P := IsScalarTower.of_algebraMap_eq (fun s ↦ congr($hw s))
  have : Algebra.IsPushout S X Y P := CommRingCat.isPushout_iff_isPushout.mp h
  let _ : Module S M := Module.compHom M G
  have : IsScalarTower S Y M := ⟨fun s y m ↦ mul_smul (G s) y m⟩
  let e := Algebra.IsPushout.cancelBaseChange S X Y P M
  -- With the algebra structures `F.toAlgebra` and `Module.compHom M G` above, the carrier of
  -- `(extendScalars F).obj ((restrictScalars G).obj M)` is by definition `X ⊗[S] M`: both are the
  -- tensor product over `S` of `X` and `M`, with `S` acting through `F` and `G`. The `show`s below
  -- use this to compare `φ` with `e.symm` elementwise.
  have key : ∀ z, φ z = e.symm (show X ⊗[S] M from z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb =>
      exact (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add e.symm a b).symm)
    | tmul x m =>
      let T := (extendScalars F).obj ((restrictScalars G).obj M)
      let U := (restrictScalars Pm).obj ((extendScalars Q).obj M)
      have h1 : (show T from x ⊗ₜ[S, F] m) =
          (show X from x) • (show T from (1 : X) ⊗ₜ[S, F] m) :=
        (ExtendScalars.smul_one_tmul F (show X from x) m).symm
      -- On `U = restrictScalars Pm (P ⊗_Y M)`, `x` acts as `Pm x`.
      have h4 : (show X from x) • (show U from (1 : P) ⊗ₜ[Y, Q] (show M from m)) =
          (show U from Pm x ⊗ₜ[Y, Q] (show M from m)) :=
        ExtendScalars.smul_one_tmul Q (Pm x) (show M from m)
      have h2 : e.symm ((show X from x) ⊗ₜ[S] (show M from m)) = Pm x ⊗ₜ[Y] (show M from m) :=
        Algebra.IsPushout.cancelBaseChange_symm_tmul S X Y P M (show X from x) m
      have hc : φ (show T from x ⊗ₜ[S, F] m) = (show U from Pm x ⊗ₜ[Y, Q] (show M from m)) := by
       calc φ (show T from x ⊗ₜ[S, F] m)
          = φ ((show X from x) • (show T from (1 : X) ⊗ₜ[S, F] m)) := congrArg _ h1
        _ = (show X from x) • φ (show T from (1 : X) ⊗ₜ[S, F] m) := map_smul _ _ _
        _ = (show X from x) • (show U from (1 : P) ⊗ₜ[Y, Q] (show M from m)) := by
          rw [hφ m]
        _ = (show U from Pm x ⊗ₜ[Y, Q] (show M from m)) := h4
      exact hc.trans h2.symm
  rw [ConcreteCategory.isIso_iff_bijective]
  have : ⇑(ConcreteCategory.hom φ) = fun z ↦ e.symm (show X ⊗[S] M from z) := funext key
  rw [this]
  exact e.symm.bijective

end ModuleCat
