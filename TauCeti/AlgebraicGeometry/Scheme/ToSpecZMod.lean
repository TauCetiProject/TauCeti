/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.Data.ZMod.Basic

/-!
# The structure morphism to `Spec ℤ/n`

A scheme `X` in which `n` vanishes, that is, with `(n : Γ(X, ⊤)) = 0`, is a scheme over
`Spec ℤ/n`: the ring map `ℤ/n → Γ(X, ⊤)` gives a morphism `X ⟶ Spec ℤ/n`. It is the only morphism
from `X` to `Spec ℤ/n`, since there is at most one ring map out of `ℤ/n`. For a prime `p` this is
the structure morphism `X ⟶ Spec 𝔽_p` of a scheme in characteristic `p`.

`ℤ/n` is lifted to universe `u` by `ULift`, so that its spectrum is a scheme in the universe of
`X`.

## Main definitions

* `AlgebraicGeometry.Scheme.toSpecZMod`: the morphism `X ⟶ Spec ℤ/n` of a scheme in which `n`
  vanishes.

## Main results

* `AlgebraicGeometry.Scheme.subsingleton_hom_spec_zmod`: there is at most one morphism
  `X ⟶ Spec ℤ/n`.
* `AlgebraicGeometry.Scheme.exists_isClosedImmersion_natCast_eq_zero`: the base change of `X` to
  `ℤ/n` is a closed subscheme of `X` through which every morphism from a scheme in which `n`
  vanishes factors.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) {n : ℕ}

/-- The morphism `X ⟶ Spec ℤ/n` of a scheme in which `n` vanishes, induced by the ring map
`ℤ/n → Γ(X, ⊤)`. For a prime `p` it is the structure morphism `X ⟶ Spec 𝔽_p`. -/
noncomputable def toSpecZMod (hX : (n : Γ(X, ⊤)) = 0) : X ⟶ Spec (.of (ULift.{u} (ZMod n))) :=
  X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom <|
    (ZMod.castHom (ringChar.dvd hX) Γ(X, ⊤)).comp ULift.ringEquiv.toRingHom)

/-- There is at most one morphism from a scheme to `Spec ℤ/n`, since there is at most one ring map
out of `ℤ/n`. In particular every such morphism is `AlgebraicGeometry.Scheme.toSpecZMod`. -/
instance subsingleton_hom_spec_zmod : Subsingleton (X ⟶ Spec (.of (ULift.{u} (ZMod n)))) := by
  refine ⟨fun f g ↦ ext_of_isAffine ?_⟩
  rw [← cancel_epi (ΓSpecIso (.of (ULift.{u} (ZMod n)))).inv]
  generalize (ΓSpecIso _).inv ≫ f.appTop = φ, (ΓSpecIso _).inv ≫ g.appTop = ψ
  ext ⟨x⟩
  exact DFunLike.congr_fun (RingHom.ext_zmod (φ.hom.comp ULift.ringEquiv.symm.toRingHom)
    (ψ.hom.comp ULift.ringEquiv.symm.toRingHom)) x

/-- **The locus where `n` vanishes.** Every scheme `X` has a closed subscheme `X₀`, its base change
to `ℤ/n`, in which `n` vanishes and through which every morphism to `X` from a scheme in which `n`
vanishes factors. -/
theorem exists_isClosedImmersion_natCast_eq_zero (n : ℕ) :
    ∃ (X₀ : Scheme.{u}) (i : X₀ ⟶ X), IsClosedImmersion i ∧ (n : Γ(X₀, ⊤)) = 0 ∧
      ∀ {Y : Scheme.{u}} (f : Y ⟶ X), (n : Γ(Y, ⊤)) = 0 → ∃ g : Y ⟶ X₀, g ≫ i = f := by
  let φ : CommRingCat.of (ULift.{u} ℤ) ⟶ .of (ULift.{u} (ZMod n)) :=
    CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp
      ((Int.castRingHom (ZMod n)).comp ULift.ringEquiv.toRingHom))
  have hφ : Function.Surjective φ := fun ⟨x⟩ ↦
    (ZMod.intCast_surjective x).elim fun m hm ↦ ⟨⟨m⟩, ULift.ext hm⟩
  have : IsClosedImmersion (Spec.map φ) := .spec_of_surjective φ hφ
  refine ⟨pullback (specULiftZIsTerminal.from X) (Spec.map φ), pullback.fst _ _, inferInstance, ?_,
    fun f hf ↦ ⟨pullback.lift f (toSpecZMod _ hf) (specULiftZIsTerminal.hom_ext _ _),
      pullback.lift_fst _ _ _⟩⟩
  have h : (n : ULift.{u} (ZMod n)) = 0 := ULift.ext (by simp)
  have h' := congr((pullback.snd (specULiftZIsTerminal.from X) (Spec.map φ)).appTop
    ((ΓSpecIso (.of (ULift.{u} (ZMod n)))).inv $h))
  rwa [map_natCast, map_natCast, map_zero, map_zero] at h'

end AlgebraicGeometry.Scheme
