/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.BanachRep.Exact

/-!
# The extension of the trivial line by itself attached to an additive character

Let `G` be a topological monoid, `𝕜` a complete nontrivially normed field and `ψ : G → 𝕜` a
continuous additive character, written as a continuous monoid homomorphism
`G →ₜ* Multiplicative 𝕜`. The **extension representation** `E(ψ)`
(`TauCeti.ContinuousRep.characterExtension`) is `𝕜²`, on which `g` acts by the unipotent matrix
`[[1, ψ g], [0, 1]]`:

```text
g • (x, y) = (x + ψ(g) y, y).
```

It is a Banach representation, and it sits in the conflation

```text
0 → 𝕜 → E(ψ) → 𝕜 → 0
```

of the strict exact structure `TauCeti.BanachRep.exactStructure`, with the trivial action on both
ends, the first map `x ↦ (x, 0)` and the second `(x, y) ↦ y`. This conflation splits exactly when
`ψ` is trivial: an equivariant section `s` of the second map has `s 1 = (a, 1)` for some `a`, and
`g • (a, 1) = (a + ψ(g), 1)`, so equivariance forces `ψ(g) = 0`. For `𝕜 = ℚ_p`, `G` a Galois group
and `ψ = log χ` with `χ` the cyclotomic character, this is the nonsplit extension of `ℚ_p` by `ℚ_p`
that shows that the strict exact structure is not the split one.

## Main definitions

* `TauCeti.BanachRep.characterExtension ψ`: the Banach representation `E(ψ)` on `𝕜 × 𝕜`.
* `TauCeti.BanachRep.characterExtensionι ψ`, `TauCeti.BanachRep.characterExtensionπ ψ`: the
  inclusion of the invariant line and the projection onto the quotient line.
* `TauCeti.BanachRep.characterExtensionShortComplex ψ`: the short complex `0 → 𝕜 → E(ψ) → 𝕜 → 0`.

## Main results

* `TauCeti.BanachRep.characterExtensionShortComplex_conflation`: the short complex is a
  conflation.
* `TauCeti.BanachRep.exists_comp_characterExtensionπ_eq_id_iff`: the second map has an
  equivariant section exactly when `ψ` is trivial.
* `TauCeti.BanachRep.nonempty_splitting_characterExtensionShortComplex_iff`: the conflation splits
  exactly when `ψ` is trivial.

## References

* J.-M. Fontaine, *Presque `C_p`-représentations*, Documenta Mathematica, Extra Volume Kato
  (2003), 285–385, §1.2.
* P. Colmez and W. Nizioł, *On the cohomology of `p`-adic analytic spaces, II: The
  `C_st`-conjecture* (2025), §2.1.
-/

public section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

namespace BanachRep

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {G : Type v} [Monoid G] [TopologicalSpace G] (ψ : G →ₜ* Multiplicative 𝕜)

/-- **The extension Banach representation `E(ψ)`** of an additive character `ψ : G → 𝕜`: the
Banach space `𝕜 × 𝕜`, on which `g` acts by `g • (x, y) = (x + ψ(g) y, y)`. -/
noncomputable abbrev characterExtension : BanachRep.{u} 𝕜 G :=
  of (ContinuousRep.characterExtension ψ)

/-- The inclusion `x ↦ (x, 0)` of the trivial line, the invariant line of `E(ψ)`. -/
noncomputable def characterExtensionι :
    of (ContinuousRep.trivial G 𝕜 𝕜) ⟶ characterExtension ψ :=
  ⟨ContinuousLinearMap.inl 𝕜 𝕜 𝕜, fun _ _ => by simp⟩

/-- The projection `(x, y) ↦ y` of `E(ψ)` onto the trivial line. -/
noncomputable def characterExtensionπ :
    characterExtension ψ ⟶ of (ContinuousRep.trivial G 𝕜 𝕜) :=
  ⟨ContinuousLinearMap.snd 𝕜 𝕜 𝕜, fun _ _ => by simp⟩

@[simp]
theorem characterExtensionι_hom : (characterExtensionι ψ).hom = ContinuousLinearMap.inl 𝕜 𝕜 𝕜 :=
  (rfl)

@[simp]
theorem characterExtensionπ_hom : (characterExtensionπ ψ).hom = ContinuousLinearMap.snd 𝕜 𝕜 𝕜 :=
  (rfl)

@[reassoc (attr := simp)]
theorem characterExtensionι_π : characterExtensionι ψ ≫ characterExtensionπ ψ = 0 := by
  ext
  simp

/-- **The short complex `0 → 𝕜 → E(ψ) → 𝕜 → 0`** of the extension representation of an additive
character, with the trivial action on both ends. -/
noncomputable abbrev characterExtensionShortComplex : ShortComplex (BanachRep.{u} 𝕜 G) :=
  ShortComplex.mk (characterExtensionι ψ) (characterExtensionπ ψ) (characterExtensionι_π ψ)

/-- **`0 → 𝕜 → E(ψ) → 𝕜 → 0` is a conflation** of the strict exact structure. -/
theorem characterExtensionShortComplex_conflation :
    exactStructure.Conflation (characterExtensionShortComplex ψ) := by
  rw [exactStructure_conflation_iff, characterExtensionι_hom, characterExtensionπ_hom,
    ← ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.coe_coe (ContinuousLinearMap.snd 𝕜 𝕜 𝕜),
    ContinuousLinearMap.coe_inl, ContinuousLinearMap.coe_snd]
  exact ⟨LinearMap.inl_injective, LinearMap.snd_surjective, Function.Exact.inl_snd⟩

/-- **The projection of `E(ψ)` has an equivariant section exactly when `ψ` is trivial.** -/
theorem exists_comp_characterExtensionπ_eq_id_iff :
    (∃ s, s ≫ characterExtensionπ ψ = 𝟙 _) ↔ ψ = 1 := by
  constructor
  · rintro ⟨s, hs⟩
    ext g
    have h2 : (s.hom 1).2 = 1 := by
      simpa [hom_comp] using congr(($hs).hom 1)
    have h := congrArg Prod.fst (s.hom_comm_apply g 1)
    simp only [ContinuousRep.trivial_apply, ContinuousRep.characterExtension_apply, h2, mul_one,
      left_eq_add] at h
    simpa using congrArg Multiplicative.ofAdd h
  · rintro rfl
    exact ⟨⟨ContinuousLinearMap.inr 𝕜 𝕜 𝕜, fun _ _ => by simp⟩, by ext; simp⟩

/-- **The conflation `0 → 𝕜 → E(ψ) → 𝕜 → 0` splits exactly when `ψ` is trivial.** -/
theorem nonempty_splitting_characterExtensionShortComplex_iff :
    Nonempty (characterExtensionShortComplex ψ).Splitting ↔ ψ = 1 := by
  refine ⟨fun ⟨σ⟩ => (exists_comp_characterExtensionπ_eq_id_iff ψ).mp ⟨σ.s, σ.s_g⟩, ?_⟩
  rintro rfl
  exact ⟨{ r := ⟨ContinuousLinearMap.fst 𝕜 𝕜 𝕜, fun _ _ => by simp⟩
           s := ⟨ContinuousLinearMap.inr 𝕜 𝕜 𝕜, fun _ _ => by simp⟩
           f_r := by ext; simp
           s_g := by ext; simp
           id := by ext <;> simp }⟩

end BanachRep

end TauCeti
