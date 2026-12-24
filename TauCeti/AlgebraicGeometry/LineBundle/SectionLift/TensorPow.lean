/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.SectionLift
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-!
# Lifts of morphisms to tensor powers

Let `f : X' ⟶ X` be a morphism of schemes and `Φ` a lift of `f` from a sheaf of modules `M` on `X`
to a sheaf of modules `M'` on `X'`, in the sense of `Scheme.Hom.IsSectionLift`. This file shows that
`Φ` induces a lift of `f` from the tensor power `Mᵐ` to `M'ᵐ` that sends each product of `m` global
sections (`Scheme.Modules.tensorPowProdSection`) to the product of their images under `Φ`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_isSectionLift_tensorPow`: lifts to tensor
  powers.

## References

* Adapted from the lifts of translations to tensor powers of the line bundle of an object in
  `src/Lib/Shimura/ThetaModuli/ThetaFamilyRigidity.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom.IsSectionLift

variable {X X' : Scheme.{u}} {f : X' ⟶ X} {M : X.Modules} {M' : X'.Modules}
  {Φ : Γ(M, ⊤) → Γ(M', ⊤)}

/-- **Lifts to tensor powers.** A lift `Φ` of `f` from `M` to `M'` induces a lift of `f` from `Mᵐ`
to `M'ᵐ` sending each product of `m` sections `e i` to the product of the `Φ (e i)`. -/
theorem exists_isSectionLift_tensorPow (hΦ : f.IsSectionLift M M' Φ) (m : ℕ) :
    ∃ Θ : Γ(TauCeti.tensorPow M m, ⊤) → Γ(TauCeti.tensorPow M' m, ⊤),
      f.IsSectionLift (TauCeti.tensorPow M m) (TauCeti.tensorPow M' m) Θ ∧
      ∀ e : Fin m → Γ(M, ⊤), Θ (Scheme.Modules.tensorPowProdSection e) =
        Scheme.Modules.tensorPowProdSection (Φ ∘ e) := by
  induction m with
  | zero => exact ⟨f.appTop, isSectionLift_appTop f, fun _ ↦ by
      rw [Scheme.Modules.tensorPowProdSection_zero, Scheme.Modules.tensorPowProdSection_zero]
      exact f.appTop.hom.map_one⟩
  | succ m ih =>
    obtain ⟨Θ, hΘ, h⟩ := ih
    obtain ⟨Θ', hΘ', h'⟩ := hΦ.exists_isSectionLift_tensorObj hΘ
    refine ⟨Θ', hΘ', fun e ↦ ?_⟩
    rw [Scheme.Modules.tensorPowProdSection_succ, Scheme.Modules.tensorPowProdSection_succ, h', h,
      Fin.comp_tail, Function.comp_apply]

end AlgebraicGeometry.Scheme.Hom.IsSectionLift
