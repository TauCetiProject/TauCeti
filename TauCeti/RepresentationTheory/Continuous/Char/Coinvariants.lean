/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Public: the statements below need `Module.Finite O (CharCoinvariants δ θ)`, which is found
-- through the instance `Representation.finite_asModule` of `AsModule`.
public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Coinvariants
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.RepresentationTheory.Continuous.Char.Projector
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Continuity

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
`TauCeti.ContinuousRep.baseChangeCharEigenspace`. If `A` is a commutative group whose order is
invertible in `L`, and `χ` is the image of `θ` under a map `O → L`, the two are related by
extension of scalars: `L ⊗[O] M_θ` is isomorphic to the `χ`-eigenspace
(`TauCeti.ContinuousRep.baseChangeCharCoinvariantsIsoBaseChangeCharEigenspace`).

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
* `TauCeti.ContinuousRep.baseChangeCharCoinvariantsIsoBaseChangeCharEigenspace`: the isomorphism
  of `L ⊗[O] M_θ` with the `χ`-eigenspace, for a group `A` whose order is invertible in `L`.
* `TauCeti.ContinuousRep.charCoinvariantsBaseChangeIso`: the isomorphism of `k ⊗[O] M_θ` with the
  coinvariants `M_θ'` for the composite `θ'` of `θ` with `O → k`.
* `TauCeti.ContinuousRep.charCoinvariantsResidualIso`: characters `θ` and `θ₂` with the same
  image in an `O`-algebra `k` give isomorphic representations `k ⊗[O] M_θ` and `k ⊗[O] M_θ₂`.

## Main results

* `Representation.CharCoinvariants.continuous_mk`: the canonical map `M → M_θ` is continuous.

## References

* OpenAI, [*Modularity of elliptic curves over imaginary quadratic fields*](
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Modularity-of-elliptic-curves-over-imaginary-quadratic-fields-October-4-2026/paper.pdf),
  Lemma 5.3.
-/

public section

open TensorProduct Representation

/-- The canonical map `M → M_θ` is continuous for the module topologies. -/
theorem Representation.CharCoinvariants.continuous_mk {R A M O : Type*} [CommSemiring R]
    [TopologicalSpace R] [CommMonoid A] [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [IsModuleTopology R M] [CommSemiring O] [TopologicalSpace O] [Algebra R O] [ContinuousSMul R O]
    (δ : Representation R A M) (θ : A →* O) [TopologicalSpace (CharCoinvariants δ θ)]
    [IsModuleTopology O (CharCoinvariants δ θ)] : Continuous (CharCoinvariants.mk δ θ) :=
  have := IsModuleTopology.toContinuousAdd O (CharCoinvariants δ θ)
  IsModuleTopology.continuous_of_linearMapₛₗ (continuous_algebraMap R O)
    (σ := algebraMap R O)
    { toFun := CharCoinvariants.mk δ θ
      map_add' := map_add _
      map_smul' r m := by rw [map_smul, algebraMap_smul] }

namespace TauCeti.ContinuousRep

variable {Γ R A M O : Type*} [Monoid Γ] [TopologicalSpace Γ] [CommRing R] [TopologicalSpace R]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsModuleTopology R M] [Module.Finite R M]

section Coinvariants

variable [CommMonoid A] [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [Algebra R O]
  [ContinuousSMul R O]
  (ρ : ContinuousRep Γ R M) (δ : Representation R A M) (hρδ : ∀ g a, Commute (ρ g) (δ a))
  (θ : A →* O) [TopologicalSpace (CharCoinvariants δ θ)]
  [IsModuleTopology O (CharCoinvariants δ θ)]

/-- **The continuous representation on the `θ`-coinvariants** `M_θ = O ⊗_{R[A]} M` of a continuous
representation `ρ` commuting with `δ`, for the `O`-module topology on `M_θ`. -/
noncomputable def charCoinvariants : ContinuousRep Γ O (CharCoinvariants δ θ) where
  toRepresentation := charCoinvariantsRep ρ.toRepresentation δ hρδ θ
  continuous_action := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
    -- The images of a finite generating family of `M` generate `M_θ`, and their orbits are the
    -- images of the orbits in `M`.
    have hv : Submodule.span R (Set.range ((↑) : s → M)) = ⊤ := by rw [Subtype.range_coe, hs]
    have hspan := (Submodule.span_range_eq_span_range_comp_of_span_eq_top (S := O) hv
      (CharCoinvariants.mk δ θ)).symm.trans (CharCoinvariants.span_range_mk δ θ)
    simpa only [toRepresentation_ofOrbitOfSpanEqTop] using
      (ofOrbitOfSpanEqTop (charCoinvariantsRep ρ.toRepresentation δ hρδ θ) hspan fun i ↦
        ((CharCoinvariants.continuous_mk δ θ).comp (ρ.continuous_orbit i)).congr fun g ↦
          (charCoinvariantsRep_mk ρ.toRepresentation δ hρδ θ g i).symm).continuous_action

@[simp]
theorem toRepresentation_charCoinvariants :
    (ρ.charCoinvariants δ hρδ θ).toRepresentation =
      charCoinvariantsRep ρ.toRepresentation δ hρδ θ :=
  (rfl)

@[simp]
theorem charCoinvariants_mk (g : Γ) (m : M) :
    ρ.charCoinvariants δ hρδ θ g (CharCoinvariants.mk δ θ m) = CharCoinvariants.mk δ θ (ρ g m) :=
  charCoinvariantsRep_mk ρ.toRepresentation δ hρδ θ g m

section BaseChange

variable {k : Type*} [CommRing k] [TopologicalSpace k] [IsTopologicalRing k] [Algebra R k]
  [ContinuousSMul R k] [Algebra O k] [IsScalarTower R O k] [ContinuousSMul O k]
  [TopologicalSpace (k ⊗[O] CharCoinvariants δ θ)]
  [IsModuleTopology k (k ⊗[O] CharCoinvariants δ θ)] (θ' : A →* k)
  [TopologicalSpace (CharCoinvariants δ θ')] [IsModuleTopology k (CharCoinvariants δ θ')]
  (h : ∀ a, algebraMap O k (θ a) = θ' a)

/-- **The continuous representation on the coinvariants commutes with extension of the
coefficients**: if `θ' : A →* k` is the composite of `θ : A →* O` with `O → k`, then the continuous
representations `k ⊗[O] M_θ` and `M_θ'` are isomorphic, by `c ⊗ mk m ↦ c • mk m`
(`Representation.charCoinvariantsBaseChangeEquiv`). -/
noncomputable def charCoinvariantsBaseChangeIso :
    Iso ((ρ.charCoinvariants δ hρδ θ).baseChange k) (ρ.charCoinvariants δ hρδ θ') :=
  let e := charCoinvariantsBaseChangeEquiv ρ.toRepresentation δ hρδ θ θ' h
  Iso.ofEquiv <| .mk e.toLinearEquiv fun g ↦ by
    rw [toRepresentation_baseChange, toRepresentation_charCoinvariants,
      toRepresentation_charCoinvariants]
    exact e.isIntertwining' g

@[simp]
theorem charCoinvariantsBaseChangeIso_tmul_mk (c : k) (m : M) :
    ρ.charCoinvariantsBaseChangeIso δ hρδ θ θ' h (c ⊗ₜ CharCoinvariants.mk δ θ m) =
      c • CharCoinvariants.mk δ θ' m := by
  rw [charCoinvariantsBaseChangeIso, Iso.ofEquiv_apply, Representation.Equiv.mk_apply,
    Representation.Equiv.toLinearEquiv_apply, Representation.Equiv.coe_toIntertwiningMap,
    charCoinvariantsBaseChangeEquiv_tmul_mk]

@[simp]
theorem charCoinvariantsBaseChangeIso_symm_mk (m : M) :
    (ρ.charCoinvariantsBaseChangeIso δ hρδ θ θ' h).symm (CharCoinvariants.mk δ θ' m) =
      1 ⊗ₜ CharCoinvariants.mk δ θ m := by
  rw [charCoinvariantsBaseChangeIso, Iso.ofEquiv_symm, Iso.ofEquiv_apply,
    Representation.Equiv.mk_symm, Representation.Equiv.mk_apply, Representation.Equiv.coe_symm,
    charCoinvariantsBaseChangeEquiv_symm_mk]

end BaseChange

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
  rw [charCoinvariantsResidualIso, Iso.ofEquiv_apply, Representation.Equiv.mk_apply,
    Representation.Equiv.toLinearEquiv_apply, Representation.Equiv.coe_toIntertwiningMap,
    charCoinvariantsResidualEquiv_tmul_mk]

@[simp]
theorem charCoinvariantsResidualIso_symm_tmul_mk
    (h : ∀ a, algebraMap O k (θ a) = algebraMap O k (θ₂ a)) (c : k) (m : M) :
    (ρ.charCoinvariantsResidualIso δ hρδ k h).symm (c ⊗ₜ CharCoinvariants.mk δ θ₂ m) =
      c ⊗ₜ CharCoinvariants.mk δ θ m := by
  rw [charCoinvariantsResidualIso, Iso.ofEquiv_symm, Iso.ofEquiv_apply,
    Representation.Equiv.mk_symm, Representation.Equiv.mk_apply, Representation.Equiv.coe_symm,
    charCoinvariantsResidualEquiv_symm_tmul_mk]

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
@[simp]
theorem toRepresentation_baseChangeCharEigenspace :
    (ρ.baseChangeCharEigenspace δ hρδ L χ).toRepresentation =
      (Representation.baseChange L ρ.toRepresentation).subrepresentation _
        (charEigenspace_baseChange_le_comap δ χ ρ.toRepresentation hρδ) := by
  simp only [baseChangeCharEigenspace, toRepresentation_subrepresentation,
    toRepresentation_baseChange]

end Eigenspace

section Rational

variable [CommGroup A] [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [Algebra R O]
  [ContinuousSMul R O]
  (ρ : ContinuousRep Γ R M) (δ : Representation R A M) (hρδ : ∀ g a, Commute (ρ g) (δ a))
  (θ : A →* O) [TopologicalSpace (CharCoinvariants δ θ)]
  [IsModuleTopology O (CharCoinvariants δ θ)]
  {L : Type*} [CommRing L] [TopologicalSpace L] [IsTopologicalRing L] [Algebra R L]
  [ContinuousSMul R L] [TopologicalSpace (L ⊗[R] M)] [IsModuleTopology L (L ⊗[R] M)]
  [Algebra O L] [IsScalarTower R O L] [ContinuousSMul O L]
  [TopologicalSpace (L ⊗[O] CharCoinvariants δ θ)]
  [IsModuleTopology L (L ⊗[O] CharCoinvariants δ θ)]
  (χ : A →* Lˣ) (h : ∀ a, algebraMap O L (θ a) = χ a)

/-- **The eigenspace is the extension of scalars of the coinvariants.** If `χ : A →* Lˣ` is the
image of `θ : A →* O` and the order of `A` is invertible in `L`, then the extension of scalars
`L ⊗[O] M_θ` of the continuous representation on the `θ`-coinvariants is isomorphic to the
continuous representation on the `χ`-eigenspace of `L ⊗[R] M`. -/
noncomputable def baseChangeCharCoinvariantsIsoBaseChangeCharEigenspace
    (hA : IsUnit (Nat.card A : L)) :
    Iso ((ρ.charCoinvariants δ hρδ θ).baseChange L) (ρ.baseChangeCharEigenspace δ hρδ L χ) :=
  let e := baseChangeCharCoinvariantsRepEquivCharEigenspaceRep δ χ ρ.toRepresentation hρδ θ h hA
  have := isModuleTopology_charEigenspace (δ.baseChange L) χ hA
  Iso.ofEquiv <| .mk e.toLinearEquiv fun g ↦ by
    rw [toRepresentation_baseChange, toRepresentation_charCoinvariants,
      toRepresentation_baseChangeCharEigenspace]
    exact e.isIntertwining' g

/-- The order of `A` times the image of `c ⊗ mk m` under
`TauCeti.ContinuousRep.baseChangeCharCoinvariantsIsoBaseChangeCharEigenspace` is `c` times the
character sum of `1 ⊗ m`. -/
theorem natCard_smul_baseChangeCharCoinvariantsIsoBaseChangeCharEigenspace_tmul_mk [Fintype A]
    (hA : IsUnit (Nat.card A : L)) (c : L) (m : M) :
    Nat.card A • ((ρ.baseChangeCharCoinvariantsIsoBaseChangeCharEigenspace δ hρδ θ χ h hA
      (c ⊗ₜ CharCoinvariants.mk δ θ m) : (δ.baseChange L).charEigenspace χ) : L ⊗[R] M) =
      c • (δ.baseChange L).charSum χ (1 ⊗ₜ m) := by
  have := isModuleTopology_charEigenspace (δ.baseChange L) χ hA
  rw [baseChangeCharCoinvariantsIsoBaseChangeCharEigenspace, Iso.ofEquiv_apply,
    Representation.Equiv.mk_apply, Representation.Equiv.toLinearEquiv_apply,
    Representation.Equiv.coe_toIntertwiningMap,
    natCard_smul_baseChangeCharCoinvariantsRepEquivCharEigenspaceRep_tmul_mk]

/-- The inverse of `TauCeti.ContinuousRep.baseChangeCharCoinvariantsIsoBaseChangeCharEigenspace`
is the restriction to the `χ`-eigenspace of the `L`-linear map `L ⊗[R] M → L ⊗[O] M_θ`,
`c ⊗ m ↦ c ⊗ mk m`. -/
@[simp]
theorem baseChangeCharCoinvariantsIsoBaseChangeCharEigenspace_symm_apply
    (hA : IsUnit (Nat.card A : L)) (v : (δ.baseChange L).charEigenspace χ) :
    (ρ.baseChangeCharCoinvariantsIsoBaseChangeCharEigenspace δ hρδ θ χ h hA).symm v =
      ((TensorProduct.mk O L _ 1).restrictScalars R ∘ₗ CharCoinvariants.mk δ θ).liftBaseChange L
        (v : L ⊗[R] M) := by
  have := isModuleTopology_charEigenspace (δ.baseChange L) χ hA
  rw [baseChangeCharCoinvariantsIsoBaseChangeCharEigenspace, Iso.ofEquiv_symm, Iso.ofEquiv_apply,
    Representation.Equiv.mk_symm, Representation.Equiv.mk_apply, Representation.Equiv.coe_symm,
    baseChangeCharCoinvariantsRepEquivCharEigenspaceRep_symm_apply]

end Rational

end TauCeti.ContinuousRep
