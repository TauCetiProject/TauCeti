/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Cusp.Count

/-!
# Cusps of Bianchi congruence subgroups at class number one

For a number field `K` of class number one and a nonzero ideal `𝔫` of `𝓞 K`, the ring of
integers is a principal ideal domain. The cusps of the Bianchi congruence groups
`Γ₀(𝔫) = K₀(𝔫)` and `Γ₀(𝔫) ∩ SL₂` are therefore parametrised by the pairs
`(𝔡, ū)` of `TauCeti.GL2K0.cuspEquiv` and `TauCeti.GL2K0.cuspEquivSL`, and the general
principal-ideal-domain count of `TauCeti.GL2K0.card_orbitRel_quotient_map` specialises to the
class-number-one formula

```text
#cusps Γ₀(𝔫) = ∑_{𝔡 ⊇ 𝔫} #((𝓞_K / 𝔤_𝔡)ˣ / im 𝓞_Kˣ),
#cusps Γ₀(𝔫) ∩ SL₂ = ∑_{𝔡 ⊇ 𝔫} #((𝓞_K / 𝔤_𝔡)ˣ / im (𝓞_Kˣ)²),
```

where `𝔤_𝔡 = 𝔡 + 𝔫 𝔡⁻¹`. At a maximal ideal the count is `2` for both groups.

## Main results

* `TauCeti.Bianchi.cusps`: the cusps of `Γ₀(𝔫)`, i.e. the orbits of the image of `K₀(𝔫)` on
  `ℙ¹(K)`.
* `TauCeti.Bianchi.cuspsSL`: the cusps of `Γ₀(𝔫) ∩ SL₂`, i.e. the orbits of the image of
  `K₀(𝔫) ∩ SL₂(𝓞_K)` on `ℙ¹(K)`.
* `TauCeti.Bianchi.card_cusps_eq_sum` and `card_cuspsSL_eq_sum`: the class-number-one cusp counts.
* `TauCeti.Bianchi.card_cusps_of_isMaximal` and `card_cuspsSL_of_isMaximal`: a maximal level has
  two cusps.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup NumberField MulAction
open scoped LinearAlgebra.Projectivization MatrixGroups

namespace TauCeti.Bianchi

variable {K : Type*} [Field K] [NumberField K]

/-- The ring of integers of a number field of class number one is a principal ideal domain. -/
private instance instIsPrincipalIdealRingOfClassNumberOne
    [Fact (NumberField.classNumber K = 1)] :
    IsPrincipalIdealRing (𝓞 K) :=
  NumberField.classNumber_eq_one_iff.mp (Fact.out)

/-- Every nonzero ideal of a ring with finite quotients has finite quotient. -/
private instance instFiniteQuotientOfNeBot {A : Type*} [CommRing A] [Ring.HasFiniteQuotients A]
    {I : Ideal A} [Fact (I ≠ 0)] : Finite (A ⧸ I) :=
  Ring.HasFiniteQuotients.finiteQuotient (Fact.out)

/-- The cusps of the Bianchi congruence group `Γ₀(𝔫) = K₀(𝔫)`: the orbits of the image of
`K₀(𝔫)` in `GL₂(K)` on the projective line `ℙ¹(K)`. -/
abbrev cusps (𝔫 : Ideal (𝓞 K)) :=
  orbitRel.Quotient ((GL2K0 𝔫).map (Matrix.GeneralLinearGroup.map (algebraMap (𝓞 K) K)))
    (ℙ K (Fin 2 → K))

/-- The cusps of the determinant-one Bianchi congruence group `Γ₀(𝔫) ∩ SL₂`. -/
abbrev cuspsSL (𝔫 : Ideal (𝓞 K)) :=
  orbitRel.Quotient (((GL2K0 𝔫).comap Matrix.SpecialLinearGroup.toGL).map
    ((Matrix.GeneralLinearGroup.map (algebraMap (𝓞 K) K)).comp Matrix.SpecialLinearGroup.toGL))
    (ℙ K (Fin 2 → K))

/-- **The class-number-one cusp count for `Γ₀(𝔫)`**: over a number field of class number one and
a nonzero level `𝔫`, the cusps of `Γ₀(𝔫)` are counted by the pairs `(𝔡, ū)` with `𝔡 ⊇ 𝔫` and
`ū` a unit modulo `𝔤_𝔡` up to the image of `𝓞_Kˣ`. -/
theorem card_cusps_eq_sum (𝔫 : Ideal (𝓞 K)) [Fact (NumberField.classNumber K = 1)]
    [Fact (𝔫 ≠ 0)] :
    Nat.card (cusps (K := K) 𝔫) =
      ∑ᶠ 𝔡 : {𝔡 : Ideal (𝓞 K) // 𝔫 ≤ 𝔡},
        Nat.card (TauCeti.GL2K0.CuspResidueClass 𝔫 ⊤ 𝔡) :=
  TauCeti.GL2K0.card_orbitRel_quotient_map (A := 𝓞 K) (K := K) 𝔫

/-- **The class-number-one cusp count for `Γ₀(𝔫) ∩ SL₂`**: the units modulo `𝔤_𝔡` are taken up
to the image of `(𝓞_Kˣ)²`. -/
theorem card_cuspsSL_eq_sum (𝔫 : Ideal (𝓞 K)) [Fact (NumberField.classNumber K = 1)]
    [Fact (𝔫 ≠ 0)] :
    Nat.card (cuspsSL (K := K) 𝔫) =
      ∑ᶠ 𝔡 : {𝔡 : Ideal (𝓞 K) // 𝔫 ≤ 𝔡},
        Nat.card (TauCeti.GL2K0.CuspResidueClass 𝔫
          (powMonoidHom 2 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range 𝔡) :=
  TauCeti.GL2K0.card_orbitRel_quotient_map_comap_toGL (A := 𝓞 K) (K := K) 𝔫

/-- At a maximal ideal of `𝓞 K` (with `K` of class number one), `Γ₀(𝔭)` has exactly two cusps. -/
theorem card_cusps_of_isMaximal (𝔭 : Ideal (𝓞 K)) [Fact (NumberField.classNumber K = 1)]
    [𝔭.IsMaximal] : Nat.card (cusps (K := K) 𝔭) = 2 :=
  TauCeti.GL2K0.card_orbitRel_quotient_map_of_isMaximal (A := 𝓞 K) (K := K) 𝔭

/-- At a maximal ideal of `𝓞 K` (with `K` of class number one), `Γ₀(𝔭) ∩ SL₂` has exactly two
cusps. -/
theorem card_cuspsSL_of_isMaximal (𝔭 : Ideal (𝓞 K)) [Fact (NumberField.classNumber K = 1)]
    [𝔭.IsMaximal] : Nat.card (cuspsSL (K := K) 𝔭) = 2 :=
  TauCeti.GL2K0.card_orbitRel_quotient_map_comap_toGL_of_isMaximal (A := 𝓞 K) (K := K) 𝔭

end TauCeti.Bianchi

end

end
