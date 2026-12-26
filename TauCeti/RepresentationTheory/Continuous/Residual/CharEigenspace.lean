/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Char.Coinvariants
public import TauCeti.NumberTheory.Padics.Module
public import TauCeti.RepresentationTheory.Continuous.Residual.Basic
public import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Algebra.CharP.Unipotent

/-!
# Residual representations on character eigenspaces

Let `ρ` be a continuous representation of a compact group `Γ` on a finite `ℤ_ℓ`-module `M`, and
`δ` a representation of a finite abelian group `A` on `M` commuting with `ρ`. For a character
`χ : A →* (PadicAlgCl ℓ)ˣ`, the `χ`-eigenspace `V_χ` of `PadicAlgCl ℓ ⊗ M` is a continuous
representation of `Γ` (`TauCeti.ContinuousRep.baseChangeCharEigenspace`). If `χ` is the image of a
character `θ` with values in a coefficient ring `O`, and the coinvariants `M_θ = O ⊗_{ℤ_ℓ[A]} M`
are free over `O`, then `M_θ` is a `Γ`-stable lattice in `V_χ`, so the residual representation of
`V_χ` is the semisimplification of `κ ⊗[O] M_θ`, where `κ` is the residue field of `PadicAlgCl ℓ`.
This holds also when `ℓ` divides the order of `A`.

Consequently, if `θ` and `θ₂` have the same reduction and `M_θ` and `M_θ₂` are both free over `O`,
then the corresponding eigenspaces have isomorphic residual representations. In particular, this
applies to `θ * ψ` and `θ` when `ψ` has `ℓ`-power order.

## Main results

These are in the namespace `TauCeti.ContinuousRep`.

* `nonempty_iso_residual_baseChangeCharEigenspace_semisimplification_charCoinvariants`:
  the residual representation of `V_χ` is the semisimplification of `κ ⊗[O] M_θ` when `M_θ` is free
  over `O`.
* `nonempty_iso_residual_baseChangeCharEigenspace_of_residue_eq`:
  characters with the same reduction have eigenspaces with isomorphic residual representations when
  both modules of coinvariants are free over `O`.
* `nonempty_iso_residual_baseChangeCharEigenspace_mul_of_pow_eq_one`:
  twisting the character by a character of `ℓ`-power order does not change the residual
  representation of the eigenspace when both modules of coinvariants are free over `O`.

## References

* OpenAI, [*Modularity of elliptic curves over imaginary quadratic fields*](
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Modularity-of-elliptic-curves-over-imaginary-quadratic-fields-October-4-2026/paper.pdf),
  Lemma 5.3 and Corollary 5.4.
-/

public section

open TensorProduct Representation Valued

namespace TauCeti.ContinuousRep

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  {ℓ : ℕ} [Fact ℓ.Prime] [TopologicalSpace 𝓀[PadicAlgCl ℓ]] [DiscreteTopology 𝓀[PadicAlgCl ℓ]]
  {A M : Type*} [CommGroup A] [Finite A] [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M]
  [TopologicalSpace M] [IsModuleTopology ℤ_[ℓ] M] [TopologicalSpace (PadicAlgCl ℓ ⊗[ℤ_[ℓ]] M)]
  [IsModuleTopology (PadicAlgCl ℓ) (PadicAlgCl ℓ ⊗[ℤ_[ℓ]] M)]
  (ρ : ContinuousRep Γ ℤ_[ℓ] M) (δ : Representation ℤ_[ℓ] A M) (hρδ : ∀ g a, Commute (ρ g) (δ a))
  {O : PadicAlgCl.CoeffRing ℓ}

/-- **The residual representation of an eigenspace is computed by the coinvariants.** If `χ` is
the image of a character `θ` with values in a coefficient ring `O`, and the `θ`-coinvariants `M_θ`
are free over `O`, then the residual representation of the `χ`-eigenspace of `PadicAlgCl ℓ ⊗ M`
is the semisimplification of `κ ⊗[O] M_θ`. -/
theorem nonempty_iso_residual_baseChangeCharEigenspace_semisimplification_charCoinvariants
    (θ : A →* O.val) [Module.Free O.val (CharCoinvariants δ θ)]
    [TopologicalSpace (CharCoinvariants δ θ)]
    [IsModuleTopology O.val (CharCoinvariants δ θ)]
    [TopologicalSpace (PadicAlgCl ℓ ⊗[O.val] CharCoinvariants δ θ)]
    [IsModuleTopology (PadicAlgCl ℓ) (PadicAlgCl ℓ ⊗[O.val] CharCoinvariants δ θ)]
    [TopologicalSpace (𝓀[PadicAlgCl ℓ] ⊗[O.val] CharCoinvariants δ θ)]
    [ContinuousAdd (𝓀[PadicAlgCl ℓ] ⊗[O.val] CharCoinvariants δ θ)]
    [IsModuleTopology 𝓀[PadicAlgCl ℓ] (𝓀[PadicAlgCl ℓ] ⊗[O.val] CharCoinvariants δ θ)]
    (χ : A →* (PadicAlgCl ℓ)ˣ) (h : ∀ a, algebraMap O.val (PadicAlgCl ℓ) (θ a) = χ a) :
    Nonempty (Iso ((ρ.baseChangeCharEigenspace δ hρδ (PadicAlgCl ℓ) χ).residual
        (V := (δ.baseChange (PadicAlgCl ℓ)).charEigenspace χ))
      ((ρ.charCoinvariants δ hρδ θ).baseChange 𝓀[PadicAlgCl ℓ]).semisimplification) :=
  nonempty_iso_residual_semisimplification_baseChange _ _
    (ρ.baseChangeCharCoinvariantsIsoBaseChangeCharEigenspace δ hρδ θ χ h
      (Nat.cast_ne_zero.2 Nat.card_pos.ne').isUnit)

/-- **Congruent characters have eigenspaces with isomorphic residual representations.** If `χ` and
`χ₂` are the images of characters `θ` and `θ₂` with values in a coefficient ring `O` with the same
reduction to the residue field `κ` of `PadicAlgCl ℓ`, and the coinvariants `M_θ` and `M_θ₂` are
free over `O`, then the `χ`- and `χ₂`-eigenspaces of `PadicAlgCl ℓ ⊗ M` have isomorphic residual
representations. -/
theorem nonempty_iso_residual_baseChangeCharEigenspace_of_residue_eq {θ θ₂ : A →* O.val}
    [Module.Free O.val (CharCoinvariants δ θ)] [Module.Free O.val (CharCoinvariants δ θ₂)]
    (hθ : ∀ a, algebraMap O.val 𝓀[PadicAlgCl ℓ] (θ a) = algebraMap O.val 𝓀[PadicAlgCl ℓ] (θ₂ a))
    {χ χ₂ : A →* (PadicAlgCl ℓ)ˣ} (h : ∀ a, algebraMap O.val (PadicAlgCl ℓ) (θ a) = χ a)
    (h₂ : ∀ a, algebraMap O.val (PadicAlgCl ℓ) (θ₂ a) = χ₂ a) :
    Nonempty (Iso ((ρ.baseChangeCharEigenspace δ hρδ (PadicAlgCl ℓ) χ).residual
        (V := (δ.baseChange (PadicAlgCl ℓ)).charEigenspace χ))
      ((ρ.baseChangeCharEigenspace δ hρδ (PadicAlgCl ℓ) χ₂).residual
        (V := (δ.baseChange (PadicAlgCl ℓ)).charEigenspace χ₂))) := by
  -- Give the coinvariants and their extensions of scalars their module topologies.
  let := moduleTopology O.val (CharCoinvariants δ θ)
  let := moduleTopology O.val (CharCoinvariants δ θ₂)
  let := moduleTopology (PadicAlgCl ℓ) (PadicAlgCl ℓ ⊗[O.val] CharCoinvariants δ θ)
  let := moduleTopology (PadicAlgCl ℓ) (PadicAlgCl ℓ ⊗[O.val] CharCoinvariants δ θ₂)
  let := moduleTopology 𝓀[PadicAlgCl ℓ] (𝓀[PadicAlgCl ℓ] ⊗[O.val] CharCoinvariants δ θ)
  let := moduleTopology 𝓀[PadicAlgCl ℓ] (𝓀[PadicAlgCl ℓ] ⊗[O.val] CharCoinvariants δ θ₂)
  have : IsModuleTopology O.val (CharCoinvariants δ θ) := ⟨rfl⟩
  have : IsModuleTopology O.val (CharCoinvariants δ θ₂) := ⟨rfl⟩
  have : IsModuleTopology (PadicAlgCl ℓ) (PadicAlgCl ℓ ⊗[O.val] CharCoinvariants δ θ) := ⟨rfl⟩
  have : IsModuleTopology (PadicAlgCl ℓ) (PadicAlgCl ℓ ⊗[O.val] CharCoinvariants δ θ₂) := ⟨rfl⟩
  have : IsModuleTopology 𝓀[PadicAlgCl ℓ] (𝓀[PadicAlgCl ℓ] ⊗[O.val] CharCoinvariants δ θ) :=
    ⟨rfl⟩
  have : IsModuleTopology 𝓀[PadicAlgCl ℓ] (𝓀[PadicAlgCl ℓ] ⊗[O.val] CharCoinvariants δ θ₂) :=
    ⟨rfl⟩
  have := IsModuleTopology.toContinuousAdd 𝓀[PadicAlgCl ℓ]
    (𝓀[PadicAlgCl ℓ] ⊗[O.val] CharCoinvariants δ θ)
  have := IsModuleTopology.toContinuousAdd 𝓀[PadicAlgCl ℓ]
    (𝓀[PadicAlgCl ℓ] ⊗[O.val] CharCoinvariants δ θ₂)
  obtain ⟨e⟩ :=
    ρ.nonempty_iso_residual_baseChangeCharEigenspace_semisimplification_charCoinvariants
      δ hρδ θ χ h
  obtain ⟨e₂⟩ :=
    ρ.nonempty_iso_residual_baseChangeCharEigenspace_semisimplification_charCoinvariants
      δ hρδ θ₂ χ₂ h₂
  obtain ⟨f⟩ := nonempty_iso_semisimplification_of_iso
    (ρ.charCoinvariantsResidualIso δ hρδ 𝓀[PadicAlgCl ℓ] hθ)
  exact ⟨e.trans (f.trans e₂.symm)⟩

/-- **A twist of `ℓ`-power order does not change the residual representation of an eigenspace.**
If `ψ` is a character with values in a coefficient ring `O` of order dividing `ℓ ^ n`, the
characters `χ` and `χ₂` are the images of `θ * ψ` and `θ`, and the corresponding coinvariants are
free over `O`, then the `χ`- and `χ₂`-eigenspaces of `PadicAlgCl ℓ ⊗ M` have isomorphic residual
representations. -/
theorem nonempty_iso_residual_baseChangeCharEigenspace_mul_of_pow_eq_one {θ ψ : A →* O.val}
    {n : ℕ} (hψ : ψ ^ ℓ ^ n = 1) [Module.Free O.val (CharCoinvariants δ (θ * ψ))]
    [Module.Free O.val (CharCoinvariants δ θ)] {χ χ₂ : A →* (PadicAlgCl ℓ)ˣ}
    (h : ∀ a, algebraMap O.val (PadicAlgCl ℓ) ((θ * ψ) a) = χ a)
    (h₂ : ∀ a, algebraMap O.val (PadicAlgCl ℓ) (θ a) = χ₂ a) :
    Nonempty (Iso ((ρ.baseChangeCharEigenspace δ hρδ (PadicAlgCl ℓ) χ).residual
        (V := (δ.baseChange (PadicAlgCl ℓ)).charEigenspace χ))
      ((ρ.baseChangeCharEigenspace δ hρδ (PadicAlgCl ℓ) χ₂).residual
        (V := (δ.baseChange (PadicAlgCl ℓ)).charEigenspace χ₂))) :=
  ρ.nonempty_iso_residual_baseChangeCharEigenspace_of_residue_eq δ hρδ
    (fun a ↦ by rw [mul_apply, map_mul,
      MonoidHom.map_apply_eq_one_of_pow_expChar_pow_eq_one hψ, mul_one]) h h₂

end TauCeti.ContinuousRep
