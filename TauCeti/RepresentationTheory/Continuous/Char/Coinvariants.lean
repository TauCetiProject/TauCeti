/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Coinvariants
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Character coinvariants and eigenspaces of continuous representations

Let `ρ` be a continuous representation of a topological monoid `Γ` on a finite `R`-module `M` with
its module topology, and let `δ` be a representation of a commutative monoid `A` on `M` commuting
with `ρ`. For a character `θ : A →* O` with values in a topological `R`-algebra `O`, the
`θ`-coinvariants `M_θ = O ⊗_{R[A]} M` (`Representation.CharCoinvariants`) form a finite `O`-module
on which `Γ` acts (`Representation.charCoinvariantsRep`). With the `O`-module topology this action
is again jointly continuous, which gives the continuous representation
`TauCeti.ContinuousRep.charCoinvariants`.

On the other side, for a character `χ : A →* Lˣ` with values in a topological ring `L`, the
`χ`-eigenspace of `L ⊗[R] M` with its subspace topology is a continuous representation of `Γ`,
`TauCeti.ContinuousRep.baseChangeCharEigenspace`. If `L` is a field, `χ` is the image of `θ` under
a map `O → L` and the order of `A` is invertible in `L`, the two are related by extension of
scalars: `L ⊗[O] M_θ` is isomorphic to the `χ`-eigenspace
(`TauCeti.ContinuousRep.charCoinvariantsBaseChangeIso`).

The typical case is that of the integral cohomology `M` of a cyclic cover of curves with its deck
group `A` and a Galois group `Γ`, `R = ℤ_ℓ`, `O` the valuation ring of a finite extension `L` of
`ℚ_ℓ` containing the values of `θ`. Then the image of `M_θ` is a `Γ`-stable lattice in the
`χ`-eigenspace `V_χ` of the rational cohomology, equal to `M_θ` when `M_θ` is torsion-free. This
holds also when `ℓ` divides the order of `A`, where `V_χ` has no integral projector.

## Main definitions

* `TauCeti.ContinuousRep.charCoinvariants`: the continuous representation of `Γ` on the
  `θ`-coinvariants.
* `TauCeti.ContinuousRep.baseChangeCharEigenspace`: the continuous representation of `Γ` on the
  `χ`-eigenspace of `L ⊗[R] M`.
* `TauCeti.ContinuousRep.charCoinvariantsBaseChangeIso`: the isomorphism of `L ⊗[O] M_θ` with
  the `χ`-eigenspace.
* `TauCeti.ContinuousRep.charCoinvariantsResidualIso`: characters `θ` and `θ₂` with the same
  image in an `O`-algebra `k` give isomorphic representations `k ⊗[O] M_θ` and `k ⊗[O] M_θ₂`.

## References

* OpenAI, [*Modularity of elliptic curves over imaginary quadratic fields*](
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Modularity-of-elliptic-curves-over-imaginary-quadratic-fields-October-4-2026/paper.pdf),
  Lemma 5.3.
-/

public section

open TensorProduct Representation

namespace TauCeti.ContinuousRep

variable {Γ R A M O : Type*} [Monoid Γ] [TopologicalSpace Γ] [CommRing R] [TopologicalSpace R]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsModuleTopology R M] [Module.Finite R M]

section Coinvariants

variable [CommMonoid A] [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [Algebra R O]
  [ContinuousSMul R O]
  (ρ : ContinuousRep Γ R M) (δ : Representation R A M) (hρδ : ∀ g a, Commute (ρ g) (δ a))
  (θ : A →* O) [TopologicalSpace (CharCoinvariants δ θ)]
  [IsModuleTopology O (CharCoinvariants δ θ)]

omit [Module.Finite R M] [IsTopologicalRing O] in
/-- The canonical map `M → M_θ` is continuous for the module topologies. -/
private theorem continuous_mk : Continuous (CharCoinvariants.mk δ θ) :=
  have := IsModuleTopology.toContinuousAdd O (CharCoinvariants δ θ)
  IsModuleTopology.continuous_of_linearMapₛₗ (continuous_algebraMap R O)
    (σ := algebraMap R O)
    { toFun := CharCoinvariants.mk δ θ
      map_add' := map_add _
      map_smul' r m := by rw [map_smul, algebraMap_smul] }

/-- **The continuous representation on the `θ`-coinvariants** `M_θ = O ⊗_{R[A]} M` of a continuous
representation `ρ` commuting with `δ`, for the `O`-module topology on `M_θ`. -/
noncomputable def charCoinvariants : ContinuousRep Γ O (CharCoinvariants δ θ) where
  toRepresentation := charCoinvariantsRep ρ.toRepresentation δ hρδ θ
  continuous_action := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
    have := IsModuleTopology.toContinuousAdd O (CharCoinvariants δ θ)
    -- The images of a finite generating family of `M` generate `M_θ`, and their orbits are the
    -- images of the orbits in `M`.
    have hspan := CharCoinvariants.span_image_mk δ θ hs
    rw [Set.image_eq_range] at hspan
    refine (IsModuleTopology.continuous_linearMap_apply_iff_of_span_eq_top _ hspan).2 fun i ↦ ?_
    refine ((continuous_mk δ θ).comp (ρ.continuous_orbit i)).congr fun g ↦ ?_
    exact (charCoinvariantsRep_mk ρ.toRepresentation δ hρδ θ g i).symm

@[simp]
theorem toRepresentation_charCoinvariants :
    (ρ.charCoinvariants δ hρδ θ).toRepresentation =
      charCoinvariantsRep ρ.toRepresentation δ hρδ θ :=
  (rfl)

@[simp]
theorem charCoinvariants_mk (g : Γ) (m : M) :
    ρ.charCoinvariants δ hρδ θ g (CharCoinvariants.mk δ θ m) = CharCoinvariants.mk δ θ (ρ g m) :=
  charCoinvariantsRep_mk ρ.toRepresentation δ hρδ θ g m

variable {θ} {θ₂ : A →* O} [TopologicalSpace (CharCoinvariants δ θ₂)]
  [IsModuleTopology O (CharCoinvariants δ θ₂)] (k : Type*) [CommRing k] [TopologicalSpace k]
  [IsTopologicalRing k] [Algebra O k] [ContinuousSMul O k]
  [TopologicalSpace (k ⊗[O] CharCoinvariants δ θ)]
  [IsModuleTopology k (k ⊗[O] CharCoinvariants δ θ)]
  [TopologicalSpace (k ⊗[O] CharCoinvariants δ θ₂)]
  [IsModuleTopology k (k ⊗[O] CharCoinvariants δ θ₂)]

/-- **Characters with equal reductions have coinvariants with isomorphic reductions**: if `θ` and
`θ₂` have the same composite with `O → k`, then the continuous representations `k ⊗[O] M_θ` and
`k ⊗[O] M_θ₂` are isomorphic, by `c ⊗ mk m ↦ c ⊗ mk m`
(`Representation.charCoinvariantsResidualEquiv`). -/
noncomputable def charCoinvariantsResidualIso
    (h : ∀ a, algebraMap O k (θ a) = algebraMap O k (θ₂ a)) :
    Iso ((ρ.charCoinvariants δ hρδ θ).baseChange k) ((ρ.charCoinvariants δ hρδ θ₂).baseChange k) :=
  Iso.ofEquiv <| .mk (charCoinvariantsResidualEquiv ρ.toRepresentation δ hρδ h).toLinearEquiv
    fun g ↦ by
      rw [toRepresentation_baseChange, toRepresentation_baseChange,
        toRepresentation_charCoinvariants, toRepresentation_charCoinvariants]
      exact (charCoinvariantsResidualEquiv ρ.toRepresentation δ hρδ h).isIntertwining' g

@[simp]
theorem charCoinvariantsResidualIso_tmul_mk
    (h : ∀ a, algebraMap O k (θ a) = algebraMap O k (θ₂ a)) (c : k) (m : M) :
    ρ.charCoinvariantsResidualIso δ hρδ k h (c ⊗ₜ CharCoinvariants.mk δ θ m) =
      c ⊗ₜ CharCoinvariants.mk δ θ₂ m := by
  rw [charCoinvariantsResidualIso, Iso.ofEquiv_apply]
  exact charCoinvariantsResidualEquiv_tmul_mk ρ.toRepresentation δ hρδ h c m

end Coinvariants

section Eigenspace

variable [Monoid A] (ρ : ContinuousRep Γ R M) (δ : Representation R A M)
  (hρδ : ∀ g a, Commute (ρ g) (δ a)) (L : Type*) [CommRing L] [TopologicalSpace L]
  [IsTopologicalRing L] [Algebra R L] [ContinuousSMul R L] [TopologicalSpace (L ⊗[R] M)]
  [IsModuleTopology L (L ⊗[R] M)] (χ : A →* Lˣ)

/-- **The continuous representation on the `χ`-eigenspace** of `L ⊗[R] M`, for a continuous
representation `ρ` commuting with `δ` and a character `χ` of `A` with values in `L`. The eigenspace
carries the subspace topology of `L ⊗[R] M`. -/
noncomputable def baseChangeCharEigenspace :
    ContinuousRep Γ L ((δ.baseChange L).charEigenspace χ) :=
  (ρ.baseChange L).subrepresentation _ fun g _ hx ↦ by
    rw [← coe_toRepresentation, toRepresentation_baseChange]
    exact charEigenspace_baseChange_le_comap δ χ ρ.toRepresentation hρδ g hx

@[simp]
theorem coe_baseChangeCharEigenspace_apply (g : Γ) (x : (δ.baseChange L).charEigenspace χ) :
    (ρ.baseChangeCharEigenspace δ hρδ L χ g x : L ⊗[R] M) = ρ.baseChange L g x :=
  coe_subrepresentation_apply ..

/-- The underlying representation of `TauCeti.ContinuousRep.baseChangeCharEigenspace` is the
restriction of the extension of scalars of `ρ` to the `χ`-eigenspace. -/
theorem toRepresentation_baseChangeCharEigenspace :
    (ρ.baseChangeCharEigenspace δ hρδ L χ).toRepresentation =
      (Representation.baseChange L ρ.toRepresentation).subrepresentation _
        (charEigenspace_baseChange_le_comap δ χ ρ.toRepresentation hρδ) := by
  ext g x
  rw [coe_toRepresentation, coe_baseChangeCharEigenspace_apply, ← coe_toRepresentation,
    toRepresentation_baseChange]
  rfl

end Eigenspace

section Rational

variable [CommGroup A] [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [Algebra R O]
  [ContinuousSMul R O]
  (ρ : ContinuousRep Γ R M) (δ : Representation R A M) (hρδ : ∀ g a, Commute (ρ g) (δ a))
  (θ : A →* O) [TopologicalSpace (CharCoinvariants δ θ)]
  [IsModuleTopology O (CharCoinvariants δ θ)]
  {L : Type*} [Field L] [TopologicalSpace L] [IsTopologicalRing L] [Algebra R L]
  [ContinuousSMul R L] [TopologicalSpace (L ⊗[R] M)] [IsModuleTopology L (L ⊗[R] M)]
  [Algebra O L] [IsScalarTower R O L] [ContinuousSMul O L]
  [TopologicalSpace (L ⊗[O] CharCoinvariants δ θ)]
  [IsModuleTopology L (L ⊗[O] CharCoinvariants δ θ)]
  (χ : A →* Lˣ) (h : ∀ a, algebraMap O L (θ a) = χ a)

/-- **The coinvariants are a lattice in the eigenspace.** If `χ : A →* Lˣ` is the image of
`θ : A →* O` and the order of `A` is invertible in `L`, then the extension of scalars `L ⊗[O] M_θ`
of the continuous representation on the `θ`-coinvariants is isomorphic to the continuous
representation on the `χ`-eigenspace of `L ⊗[R] M`. -/
noncomputable def charCoinvariantsBaseChangeIso (hA : IsUnit (Nat.card A : L)) :
    Iso ((ρ.charCoinvariants δ hρδ θ).baseChange L) (ρ.baseChangeCharEigenspace δ hρδ L χ) :=
  Iso.ofEquiv <| .mk
    (charCoinvariantsRepBaseChangeEquiv δ χ ρ.toRepresentation hρδ θ h hA).toLinearEquiv fun g ↦ by
      rw [toRepresentation_baseChange, toRepresentation_charCoinvariants,
        toRepresentation_baseChangeCharEigenspace]
      exact (charCoinvariantsRepBaseChangeEquiv δ χ ρ.toRepresentation hρδ θ h hA).isIntertwining' g

/-- The inverse of `TauCeti.ContinuousRep.charCoinvariantsBaseChangeIso` sends a pure tensor
`c ⊗ m` of the `χ`-eigenspace to `c ⊗ mk m`. -/
@[simp]
theorem charCoinvariantsBaseChangeIso_symm_apply_tmul (hA : IsUnit (Nat.card A : L)) (c : L)
    (m : M) (hm : c ⊗ₜ[R] m ∈ (δ.baseChange L).charEigenspace χ) :
    (ρ.charCoinvariantsBaseChangeIso δ hρδ θ χ h hA).symm ⟨c ⊗ₜ m, hm⟩ =
      c ⊗ₜ CharCoinvariants.mk δ θ m := by
  rw [← (ρ.charCoinvariantsBaseChangeIso δ hρδ θ χ h hA).symm_apply_apply
    (c ⊗ₜ CharCoinvariants.mk δ θ m)]
  congr 1
  rw [charCoinvariantsBaseChangeIso, Iso.ofEquiv_apply,
    ← charCoinvariantsRepBaseChangeEquiv_symm_apply_tmul δ χ ρ.toRepresentation hρδ θ h hA c m hm]
  exact ((charCoinvariantsRepBaseChangeEquiv δ χ ρ.toRepresentation hρδ θ h hA).apply_symm_apply
    _).symm

end Rational

end TauCeti.ContinuousRep
