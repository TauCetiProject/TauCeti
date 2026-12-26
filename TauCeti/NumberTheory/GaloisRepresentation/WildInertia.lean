/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Tame.Presentation
public import TauCeti.NumberTheory.LocalField.WildInertia.Basic
public import TauCeti.RingTheory.Deformation.ContinuousLift

/-!
# Lifts trivial on wild inertia

Let `K` be a nonarchimedean local field with residue field of order `q`, absolute Galois group
`G_K` and wild inertia `P_K`, and let `ρ₀` be a residual representation of `G_K` over a field `k` in
which `q` is nonzero. If `ρ₀` is trivial on `P_K`, so is every lift of `ρ₀`: the group `P_K` is
pro-`p` for the residue characteristic `p` of `K`, and a matrix reducing to the identity has no
torsion of order invertible in `k` (`TauCeti.Deformation.Lift.le_ker_of_isProP` and
`TauCeti.Deformation.ContinuousLift.le_ker_of_isProP`). In particular,
every lift of a residual representation inflated from the Iwasawa group
`⟨σ, τ | σ τ σ⁻¹ = τ ^ q⟩ ≃ₜ* G_K / P_K` is trivial on the kernel of the projection
`TauCeti.toIwasawaGroup`.

## Main results

* `TauCeti.Deformation.Lift.wildInertiaSubgroup_le_ker` and
  `TauCeti.Deformation.ContinuousLift.wildInertiaSubgroup_le_ker`: lifts of a residual
  representation trivial on wild inertia are trivial on wild inertia.
* `TauCeti.Deformation.Lift.ker_toIwasawaGroup_le_ker` and
  `TauCeti.Deformation.ContinuousLift.ker_toIwasawaGroup_le_ker`: lifts of a residual representation
  inflated from the Iwasawa group are trivial on the kernel of the projection onto it.
-/

public section

open Matrix ValuativeRel

universe u v w x

namespace TauCeti.Deformation

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n]
  {K : Type w} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

section WildInertia

/-- The residue characteristic of `K` is nonzero in every field in which `q` is. -/
private theorem natCast_ringChar_ne_zero (hq : (Nat.card 𝓀[K] : k) ≠ 0) :
    (ringChar 𝓀[K] : k) ≠ 0 :=
  ne_zero_of_dvd_ne_zero hq <| Nat.cast_dvd_cast <|
    ringChar.dvd (by rw [← nsmul_one, card_nsmul_eq_zero'])

variable {ρ₀ : Field.absoluteGaloisGroup K →* GL n k} (hρ₀ : wildInertiaSubgroup K ≤ ρ₀.ker)
  (hq : (Nat.card 𝓀[K] : k) ≠ 0)
include hρ₀ hq

/-- **Lifts stay trivial on wild inertia.** If `q` is nonzero in `k`, every lift of a residual
representation of `G_K` trivial on wild inertia is trivial on wild inertia. -/
theorem Lift.wildInertiaSubgroup_le_ker {A : ArtinLocalAlg Λ k} (ρ : Lift ρ₀ A) :
    wildInertiaSubgroup K ≤ ρ.toMonoidHom.ker :=
  ρ.le_ker_of_isProP (isProP_wildInertiaSubgroup K (ringChar 𝓀[K])) (natCast_ringChar_ne_zero hq)
    hρ₀

/-- If `q` is nonzero in `k`, every continuous lift of a residual representation of `G_K` trivial on
wild inertia is trivial on wild inertia. -/
theorem ContinuousLift.wildInertiaSubgroup_le_ker {A : CompleteLocalAlg Λ k}
    (ρ : ContinuousLift ρ₀ A) : wildInertiaSubgroup K ≤ ρ.toMonoidHom.ker :=
  ρ.le_ker_of_isProP (isProP_wildInertiaSubgroup K (ringChar 𝓀[K])) (natCast_ringChar_ne_zero hq)
    hρ₀

end WildInertia

section Iwasawa

variable {σ : Field.absoluteGaloisGroup K} {τ : inertiaSubgroup K} (hσ : IsArithFrobeniusLift K σ)
  (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
  {ρbar : IwasawaGroup K →* GL n k}

private theorem wildInertiaSubgroup_le_ker_comp_toIwasawaGroup :
    wildInertiaSubgroup K ≤ (ρbar.comp
      (toIwasawaGroup hσ τ hτ : Field.absoluteGaloisGroup K →* IwasawaGroup K)).ker := by
  rw [← ker_toIwasawaGroup hσ hτ, ← MonoidHom.comap_ker]
  exact MonoidHom.ker_le_comap _ _

variable (hq : (Nat.card 𝓀[K] : k) ≠ 0)
include hq

/-- If `q` is nonzero in `k`, every lift of the inflation to `G_K` of a representation of the
Iwasawa group is trivial on the kernel of the projection onto the Iwasawa group. -/
theorem Lift.ker_toIwasawaGroup_le_ker {A : ArtinLocalAlg Λ k}
    (ρ : Lift (ρbar.comp (toIwasawaGroup hσ τ hτ : Field.absoluteGaloisGroup K →* IwasawaGroup K))
      A) :
    (toIwasawaGroup hσ τ hτ : Field.absoluteGaloisGroup K →* IwasawaGroup K).ker ≤
      ρ.toMonoidHom.ker :=
  (ker_toIwasawaGroup hσ hτ).trans_le <|
    ρ.wildInertiaSubgroup_le_ker (wildInertiaSubgroup_le_ker_comp_toIwasawaGroup hσ hτ) hq

/-- If `q` is nonzero in `k`, every continuous lift of the inflation to `G_K` of a representation of
the Iwasawa group is trivial on the kernel of the projection onto the Iwasawa group. -/
theorem ContinuousLift.ker_toIwasawaGroup_le_ker {A : CompleteLocalAlg Λ k}
    (ρ : ContinuousLift
      (ρbar.comp (toIwasawaGroup hσ τ hτ : Field.absoluteGaloisGroup K →* IwasawaGroup K)) A) :
    (toIwasawaGroup hσ τ hτ : Field.absoluteGaloisGroup K →* IwasawaGroup K).ker ≤
      ρ.toMonoidHom.ker :=
  (ker_toIwasawaGroup hσ hτ).trans_le <|
    ρ.wildInertiaSubgroup_le_ker (wildInertiaSubgroup_le_ker_comp_toIwasawaGroup hσ hτ) hq

end Iwasawa

end TauCeti.Deformation
