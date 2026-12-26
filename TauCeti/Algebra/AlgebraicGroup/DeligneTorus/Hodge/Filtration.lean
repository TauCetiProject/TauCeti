/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Hodge

/-!
# The Hodge filtration as the weight filtration of `μ_h⁻¹`

Let `V` be a real representation of the Deligne torus `S`, with Hodge components `V^{p,q}` in
`ℂ ⊗[ℝ] V`. Its **Hodge filtration** is the decreasing filtration
`Fᵃ V = ⨁_{p ≥ a} V^{p,q}` (`TauCeti.DeligneTorus.hodgeFiltration`). No purity is assumed, so all
second indices `q` occur.

Let `h : S → G` be a homomorphism to a real group and `V` a representation of `G`, regarded as a
representation of `S` through `h`. The cocharacter `μ_h(z) = h_ℂ(z, 1)` of `G_ℂ` acts on `V^{p,q}`
by `z ^ (-p)`, since the point `(z, 1)` of `S_ℂ ≅ 𝔾ₘ × 𝔾ₘ` acts there by the character `(-p, -q)`.
So the opposite cocharacter `μ_h⁻¹` has weight `p` on `V^{p,q}`: its weight space of weight `p` on
the complexification `ℂ ⊗[ℝ] V` is `⨁_q V^{p,q}`, and the step at `a` of its weight filtration is
the Hodge filtration `Fᵃ V`. This is the sign convention that makes the stabilizer of the Hodge
filtration the dynamic parabolic of `μ_h⁻¹`.

## Main declarations

* `TauCeti.DeligneTorus.hodgeFiltration`: the Hodge filtration `Fᵃ V` of a representation of `S`.
* `TauCeti.DeligneTorus.cocharacterWeightSpace_oppositeCocharacter_cocharacter`: the weight space
  of weight `p` of `μ_h⁻¹` is the sum of the Hodge components `V^{p,q}`.
* `TauCeti.DeligneTorus.weightFiltration_oppositeCocharacter_cocharacter`: the weight filtration of
  `μ_h⁻¹` is the Hodge filtration.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §2, *Hodge structures as representations of
  `S`*, pp. 26–27, and *Flag varieties*, pp. 23–24.
* P. Deligne, *Travaux de Shimura*, Séminaire Bourbaki, exposé 389 (1971), §1.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti.DeligneTorus

section Filtration

variable (V : Type*) [AddCommGroup V] [Module ℝ V] [Comodule ℝ S V]

/-- **The Hodge filtration** `Fᵃ V = ⨁_{p ≥ a} V^{p,q}` of a real representation `V` of the Deligne
torus, as a subspace of `ℂ ⊗[ℝ] V`. -/
noncomputable def hodgeFiltration (a : ℤ) : Submodule ℂ (ℂ ⊗[ℝ] V) :=
  ⨆ p ≥ a, ⨆ q, hodgeComponent V p q

/-- The step `Fᵃ V` of the Hodge filtration is the sum of the Hodge components `V^{p,q}` with
`a ≤ p`. -/
theorem hodgeFiltration_def (a : ℤ) :
    hodgeFiltration V a = ⨆ p ≥ a, ⨆ q, hodgeComponent V p q :=
  (rfl)

variable {V} in
/-- The Hodge component `V^{p,q}` lies in every step `Fᵃ V` with `a ≤ p`. -/
theorem hodgeComponent_le_hodgeFiltration {a p : ℤ} (h : a ≤ p) (q : ℤ) :
    hodgeComponent V p q ≤ hodgeFiltration V a :=
  le_iSup₂_of_le p h (le_iSup_of_le q le_rfl)

/-- The Hodge filtration is decreasing. -/
theorem hodgeFiltration_antitone : Antitone (hodgeFiltration V) :=
  fun _ _ hab ↦ iSup₂_le fun _ hp ↦ iSup_le fun q ↦
    hodgeComponent_le_hodgeFiltration (hab.trans hp) q

end Filtration

section Cocharacter

/-- The cocharacter `z ↦ (z, 1)` of the complex Deligne torus `S_ℂ ≅ 𝔾ₘ × 𝔾ₘ`. Composing it with
the complexification of `h` gives `μ_h` (`TauCeti.DeligneTorus.cocharacter`). -/
private noncomputable abbrev firstCocharacter : ℂ ⊗[ℝ] S →ₐc[ℂ] LaurentPolynomial ℂ :=
  BialgHom.cocharacter (R := ℂ) (H := ℂ ⊗[ℝ] S) splittingBialgEquiv.toBialgHom
    (AddMonoidHom.fst ℤ ℤ).toMultiplicative

private theorem hom_cocharacter {H : CommHopfAlgCat ℝ} (h : H ⟶ CommHopfAlgCat.of ℝ S) :
    (cocharacter h).hom.oppositeCocharacter = firstCocharacter.oppositeCocharacter.comp
      (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) h.hom) := by
  rw [cocharacter_def, CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_ofHom,
    CommHopfAlgCat.hom_baseChangeMap, BialgHom.oppositeCocharacter_eq_comp_domCongrBialgEquiv_neg,
    BialgHom.oppositeCocharacter_eq_comp_domCongrBialgEquiv_neg, BialgHom.comp_assoc]

variable (V : Type*) [AddCommGroup V] [Module ℝ V] [Comodule ℝ S V]

/-- The opposite of `z ↦ (z, 1)` has weight `p` exactly on the Hodge components `V^{p,q}`. -/
private theorem cocharacterWeightSpace_oppositeCocharacter_firstCocharacter (p : ℤ) :
    letI := Comodule.baseChange (R := ℝ) (H := S) (M := V) ℂ
    firstCocharacter.oppositeCocharacter.cocharacterWeightSpace (ℂ ⊗[ℝ] V) p =
      ⨆ q, hodgeComponent V p q := by
  let _ := Comodule.baseChange (R := ℝ) (H := S) (M := V) ℂ
  rw [← BialgHom.cocharacter_inv, BialgHom.cocharacterWeightSpace_cocharacter]
  simp only [DiagonalizableGroup.pairing_def, hodgeComponent_def]
  refine le_antisymm (iSup₂_le fun χ hχ ↦ ?_) (iSup_le fun q ↦ ?_)
  · obtain ⟨⟨p', q⟩, rfl⟩ : ∃ pq : ℤ × ℤ, Multiplicative.ofAdd (-pq.1, -pq.2) = χ :=
      ⟨-χ.toAdd, by simp⟩
    obtain rfl : p' = p := by simpa using hχ
    exact le_iSup_of_le q le_rfl
  · exact le_iSup₂_of_le (Multiplicative.ofAdd (-p, -q)) (by simp) le_rfl

variable {H : CommHopfAlgCat ℝ} (h : H ⟶ CommHopfAlgCat.of ℝ S)
variable (W : Type*) [AddCommGroup W] [Module ℝ W] [Comodule ℝ H W]

/-- **The weight spaces of `μ_h⁻¹` are the Hodge pieces.** For a representation `W` of a real group
`G` and `h : S → G`, the weight space of weight `p` of the opposite of `μ_h` on `ℂ ⊗[ℝ] W` is the
sum of the Hodge components `W^{p,q}` of `W`, regarded as a representation of `S` through `h`. -/
theorem cocharacterWeightSpace_oppositeCocharacter_cocharacter (p : ℤ) :
    letI := Comodule.baseChange (R := ℝ) (H := H) (M := W) ℂ
    (cocharacter h).hom.oppositeCocharacter.cocharacterWeightSpace (ℂ ⊗[ℝ] W) p =
      letI := Comodule.Corestrict (M := W) h.hom.toCoalgHom
      ⨆ q, hodgeComponent W p q := by
  let _ := Comodule.baseChange (R := ℝ) (H := H) (M := W) ℂ
  let _ := Comodule.Corestrict (M := W) h.hom.toCoalgHom
  rw [← cocharacterWeightSpace_oppositeCocharacter_firstCocharacter, hom_cocharacter,
    Comodule.baseChange_corestrict (R := ℝ) (M := W) ℂ h.hom.toCoalgHom]
  exact (BialgHom.cocharacterWeightSpace_corestrict (R := ℂ) (M := ℂ ⊗[ℝ] W)
    firstCocharacter.oppositeCocharacter (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) h.hom)
    p).symm

/-- **The Hodge filtration is the weight filtration of `μ_h⁻¹`.** For a representation `W` of a
real group `G` and `h : S → G`, the step at `a` of the weight filtration of the opposite of `μ_h`
on `ℂ ⊗[ℝ] W` is the step `Fᵃ W` of the Hodge filtration of `W`, regarded as a representation of
`S` through `h`. -/
theorem weightFiltration_oppositeCocharacter_cocharacter (a : ℤ) :
    letI := Comodule.baseChange (R := ℝ) (H := H) (M := W) ℂ
    (cocharacter h).hom.oppositeCocharacter.weightFiltration (ℂ ⊗[ℝ] W) a =
      letI := Comodule.Corestrict (M := W) h.hom.toCoalgHom
      hodgeFiltration W a := by
  let _ := Comodule.baseChange (R := ℝ) (H := H) (M := W) ℂ
  rw [BialgHom.weightFiltration_def, hodgeFiltration_def]
  exact biSup_congr fun p _ ↦ cocharacterWeightSpace_oppositeCocharacter_cocharacter h W p

end Cocharacter

end TauCeti.DeligneTorus
