/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Norm.Coefficients
public import TauCeti.NumberTheory.LocalField.Norm.GaloisAction
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Continuous.CharProjector

/-!
# Character components of norm-compatible principal units with coefficients

Let `K 0 → K 1 → ⋯` be a tower of local fields of residue characteristic `p` over a local field
`F`, and let `ρ n : G →* (K n ≃ₐ[F] K n)` be a compatible family of actions of a monoid `G`, so
that `G` acts coordinatewise on the module `lim U¹(K n)` of norm-compatible principal-unit
families (`TauCeti.PrincipalUnitNormLimit.galoisRep`). For a commutative `ℤ_[p]`-algebra `O`
this file extends the action `O`-linearly to the families with coefficients
`O ⊗[ℤ_[p]] lim U¹(K n)`, and cuts out the components on which a finite group acts through a
character.

The action with coefficients (`TauCeti.PrincipalUnitNormLimit.tensorGaloisRep`) is the base change
of the action on `lim U¹(K n)`. Each element acts by a continuous `O`-linear map for the
contraction topology, the action is computed levelwise through the projections
`TauCeti.PrincipalUnitNormLimit.tensorProj`, and it is jointly continuous when each `ρ n` is
locally constant.

Now let `ι : Δ →* G` be a homomorphism from a finite group and `ω : Δ →* Oˣ` a character. The
`ω`-component (`TauCeti.PrincipalUnitNormLimit.charComponent`) is the submodule of families `x`
with `ι d • x = ω(d) x` for every `d ∈ Δ`. It is closed when `O` is free over `ℤ_[p]`, and
compact when `O` is finite free; for such `O` membership is detected on the finite levels. The
projector onto it is the character projector `ContRepresentation.charProjector` of the action with
coefficients, the continuous `O`-linear map `e_ω = (#Δ)⁻¹ ∑_{d ∈ Δ} ω(d)⁻¹ ι(d)` through which
the character idempotent `TauCeti.charIdempotent ω` acts. It is idempotent and commutes with
every element of `G` commuting with the image of `Δ`, by the generic theory; here we show that it
has image the `ω`-component as soon as `#Δ` is a unit of `O`, kills the components of the other
characters when `O` is a domain, and commutes with the levelwise projectors.

For the Lubin–Tate tower of the unramified quadratic extension `Φ` of `ℚ_[p]` with `p ≥ 5`, `O`
the integers of `Φ`, `Δ` the Galois group of the first layer of the tower, embedded in the Galois
group of the whole tower as its torsion subgroup, and `ω` its action on the torsion of the formal
group, `#Δ = p² - 1` is a unit of `O`, and the `ω`-component is the
module of local units of Burungale–Kobayashi–Ota.

## Main definitions

* `TauCeti.PrincipalUnitNormLimit.tensorGaloisRep`: the Galois action on the norm-compatible
  families with coefficients.
* `TauCeti.PrincipalUnitNormLimit.charComponent`: the `ω`-component of a finite group `Δ`.

## Main results

* `TauCeti.PrincipalUnitNormLimit.tensorProj_tensorGaloisRep`: the action is computed levelwise.
* `TauCeti.PrincipalUnitNormLimit.continuous_uncurry_tensorGaloisRep`: joint continuity.
* `TauCeti.PrincipalUnitNormLimit.isCompact_charComponent`: the `ω`-component is compact.
* `TauCeti.PrincipalUnitNormLimit.mem_charComponent_iff_forall_tensorProj`: membership in the
  `ω`-component is detected levelwise.
* `TauCeti.PrincipalUnitNormLimit.range_charProjector_eq_charComponent`: the image of `e_ω` is
  the `ω`-component.
* `TauCeti.PrincipalUnitNormLimit.tensorProj_charProjector`: `e_ω` commutes with the projections.

## References

* A. A. Burungale, S. Kobayashi and K. Ota, *Rubin's conjecture on local units in the
  anticyclotomic tower at inert primes*, Annals of Mathematics 194 (2021), §2.
-/

public section

noncomputable section

open TensorProduct ValuativeRel IsLocalRing IsNonarchimedeanLocalField MonoidAlgebra

namespace TauCeti

universe u

variable (K : ℕ → Type u) [∀ n, Field (K n)] [∀ n, ValuativeRel (K n)]
  [∀ n, TopologicalSpace (K n)] [∀ n, IsNonarchimedeanLocalField (K n)]
  [∀ n, Algebra (K n) (K (n + 1))] [∀ n, ValuativeExtension (K n) (K (n + 1))]
  (p : ℕ) [Fact p.Prime] [∀ n, CharP 𝓀[K n] p]
  {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [∀ n, Algebra F (K n)] [∀ n, ValuativeExtension F (K n)] {G : Type*} [Monoid G]

namespace PrincipalUnitNormLimit

/-! ### The Galois action with coefficients -/

section Action

variable (O : Type*) [CommRing O] [Algebra ℤ_[p] O]
  (ρ : ∀ n, G →* (K n ≃ₐ[F] K n))
  (hρ : ∀ n g x, ρ (n + 1) g (algebraMap (K n) (K (n + 1)) x) =
    algebraMap (K n) (K (n + 1)) (ρ n g x))

/-- **The Galois action on norm-compatible families with coefficients.** The element `g` acts on
`O ⊗[ℤ_[p]] lim U¹(K n)` by `id ⊗ (g • ·)`, the base change of the coordinatewise action
`TauCeti.PrincipalUnitNormLimit.galoisRep`. Each element acts by a continuous `O`-linear map for
the contraction topology. -/
def tensorGaloisRep : ContRepresentation O G (O ⊗[ℤ_[p]] principalUnitNormLimit K p) :=
  .ofMonoidHom
    { toFun g :=
        { toLinearMap := (galoisRep K p ρ hρ g).toLinearMap.baseChange O
          cont := (continuous_lTensor_contractionTopology (galoisRep K p ρ hρ g).continuous).congr
            fun x ↦ congrFun (LinearMap.baseChange_eq_lTensor _).symm x }
      map_one' := ContinuousLinearMap.ext fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul a u => simp
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      map_mul' g h := ContinuousLinearMap.ext fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul a u => simp
        | add x y hx hy => simp_all }

/-- The Galois action with coefficients sends `a ⊗ u` to `a ⊗ g • u`. -/
@[simp]
theorem tensorGaloisRep_tmul (g : G) (a : O) (u : principalUnitNormLimit K p) :
    tensorGaloisRep K p O ρ hρ g (a ⊗ₜ u) = a ⊗ₜ galoisRep K p ρ hρ g u :=
  (rfl)

/-- The underlying representation of the Galois action with coefficients is the base change of
the Galois action on the norm-compatible families. -/
theorem toRepresentation_tensorGaloisRep :
    (tensorGaloisRep K p O ρ hρ).toRepresentation =
      Representation.baseChange O (galoisRep K p ρ hρ).toRepresentation :=
  MonoidHom.ext fun g ↦ LinearMap.ext fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a u => simp [ContRepresentation.toMonoidHom_apply]
    | add x y hx hy => simp_all

/-- **The Galois action with coefficients is computed levelwise.** The level-`n` projection of
`g • x` is `ρ n g`, tensored with `O`, applied to the level-`n` projection of `x`. -/
theorem tensorProj_tensorGaloisRep (n : ℕ) (g : G) (x : O ⊗[ℤ_[p]] principalUnitNormLimit K p) :
    tensorProj K p O n (tensorGaloisRep K p O ρ hρ g x) =
      Representation.baseChange O (principalUnitGaloisRep F (K n) p).toRepresentation (ρ n g)
        (tensorProj K p O n x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a u => simp [ContRepresentation.toMonoidHom_apply]
  | add x y hx hy => simp_all

/-- **The Galois action with coefficients is jointly continuous.** If each `ρ n` is locally
constant, as is the restriction of a profinite Galois group to a finite level, then the action
map `G × (O ⊗[ℤ_[p]] lim U¹(K n)) → O ⊗[ℤ_[p]] lim U¹(K n)` is continuous. -/
theorem continuous_uncurry_tensorGaloisRep [TopologicalSpace G]
    (hc : ∀ n, IsLocallyConstant (ρ n)) :
    Continuous fun x : G × (O ⊗[ℤ_[p]] principalUnitNormLimit K p) ↦
      tensorGaloisRep K p O ρ hρ x.1 x.2 := by
  refine continuous_contractionTopology_iff.mpr fun φ ↦ ?_
  -- Contracting against `φ` intertwines the action with coefficients with the action itself.
  have h (g : G) (x : O ⊗[ℤ_[p]] principalUnitNormLimit K p) :
      TensorProduct.lid ℤ_[p] _ (φ.rTensor _ (tensorGaloisRep K p O ρ hρ g x)) =
        galoisRep K p ρ hρ g (TensorProduct.lid ℤ_[p] _ (φ.rTensor _ x)) := by
    induction x using TensorProduct.inductionOn with
    | tmul a u => simp
    | add x y hx hy => simp_all
  simp only [h]
  exact (continuous_uncurry_galoisRep K p ρ hρ hc).comp
    (continuous_fst.prodMk ((continuous_contraction φ).comp continuous_snd))

end Action

/-! ### Character components and their projectors -/

section Component

variable (O : Type*) [CommRing O] [Algebra ℤ_[p] O]
  (ρ : ∀ n, G →* (K n ≃ₐ[F] K n))
  (hρ : ∀ n g x, ρ (n + 1) g (algebraMap (K n) (K (n + 1)) x) =
    algebraMap (K n) (K (n + 1)) (ρ n g x))
  {Δ : Type*} [Monoid Δ] (ι : Δ →* G) (ω : Δ →* Oˣ)

/-- **The `ω`-component** of the norm-compatible families with coefficients, for a homomorphism
`ι : Δ →* G` and a character `ω : Δ →* Oˣ`: the families `x` on which every `ι d` acts by the
scalar `ω d`. It is the joint eigenspace `Representation.charEigenspace` of the restriction of
the Galois action to `Δ`. -/
def charComponent : Submodule O (O ⊗[ℤ_[p]] principalUnitNormLimit K p) :=
  Representation.charEigenspace ((tensorGaloisRep K p O ρ hρ).toRepresentation.comp ι) ω

/-- The `ω`-component is the joint eigenspace of the restriction of the Galois action to `Δ`. -/
theorem charComponent_def :
    charComponent K p O ρ hρ ι ω =
      Representation.charEigenspace ((tensorGaloisRep K p O ρ hρ).toRepresentation.comp ι) ω :=
  (rfl)

/-- A family lies in the `ω`-component exactly when every `ι d` acts on it by `ω d`. -/
@[simp]
theorem mem_charComponent_iff {x : O ⊗[ℤ_[p]] principalUnitNormLimit K p} :
    x ∈ charComponent K p O ρ hρ ι ω ↔ ∀ d, tensorGaloisRep K p O ρ hρ (ι d) x = (ω d : O) • x :=
  Representation.mem_charEigenspace_iff _ _

/-- For free `O`, the `ω`-component is closed. -/
theorem isClosed_charComponent [Module.Free ℤ_[p] O] :
    IsClosed (charComponent K p O ρ hρ ι ω : Set (O ⊗[ℤ_[p]] principalUnitNormLimit K p)) :=
  (tensorGaloisRep K p O ρ hρ).isClosed_charEigenspace ι ω

/-- **The `ω`-component is compact** for finite free `O`. -/
theorem isCompact_charComponent [Module.Free ℤ_[p] O] [Module.Finite ℤ_[p] O] :
    IsCompact (charComponent K p O ρ hρ ι ω : Set (O ⊗[ℤ_[p]] principalUnitNormLimit K p)) :=
  (isClosed_charComponent K p O ρ hρ ι ω).isCompact

/-- For finite free `O`, the `ω`-component is a compact space. -/
instance instCompactSpaceCharComponent [Module.Free ℤ_[p] O] [Module.Finite ℤ_[p] O] :
    CompactSpace (charComponent K p O ρ hρ ι ω) :=
  isCompact_iff_compactSpace.mp (isCompact_charComponent K p O ρ hρ ι ω)

/-- **The `ω`-component is stable under the elements commuting with `Δ`.** If `g` commutes with
every `ι d`, it carries the `ω`-component into itself; for commutative `G` this is every `g`. -/
theorem tensorGaloisRep_mem_charComponent {g : G} (hg : ∀ d, Commute g (ι d))
    {x : O ⊗[ℤ_[p]] principalUnitNormLimit K p} (hx : x ∈ charComponent K p O ρ hρ ι ω) :
    tensorGaloisRep K p O ρ hρ g x ∈ charComponent K p O ρ hρ ι ω :=
  (tensorGaloisRep K p O ρ hρ).toRepresentation.apply_mem_charEigenspace_of_forall_commute hg hx

end Component

/-! The projector `e_ω` onto the `ω`-component is the character projector
`ContRepresentation.charProjector (tensorGaloisRep K p O ρ hρ) ι ω` of the action with
coefficients; its idempotence and its commutation with the elements commuting with `Δ` are the
generic `ContRepresentation.charProjector_charProjector` and
`ContRepresentation.charProjector_apply_of_forall_commute`. -/

section Projector

variable (O : Type*) [CommRing O] [Algebra ℤ_[p] O]
  (ρ : ∀ n, G →* (K n ≃ₐ[F] K n))
  (hρ : ∀ n g x, ρ (n + 1) g (algebraMap (K n) (K (n + 1)) x) =
    algebraMap (K n) (K (n + 1)) (ρ n g x))
  {Δ : Type*} [Group Δ] [Fintype Δ] (ι : Δ →* G) (ω : Δ →* Oˣ)

/-- The projector `e_ω` takes values in the `ω`-component. -/
theorem charProjector_apply_mem_charComponent (x : O ⊗[ℤ_[p]] principalUnitNormLimit K p) :
    (tensorGaloisRep K p O ρ hρ).charProjector ι ω x ∈ charComponent K p O ρ hρ ι ω :=
  (tensorGaloisRep K p O ρ hρ).charProjector_apply_mem ι ω x

/-- When `#Δ` is a unit of `O`, the projector `e_ω` fixes the `ω`-component. -/
theorem charProjector_apply_of_mem_charComponent (hΔ : IsUnit (Nat.card Δ : O))
    {x : O ⊗[ℤ_[p]] principalUnitNormLimit K p} (hx : x ∈ charComponent K p O ρ hρ ι ω) :
    (tensorGaloisRep K p O ρ hρ).charProjector ι ω x = x :=
  (tensorGaloisRep K p O ρ hρ).charProjector_apply_of_mem ι ω hΔ hx

/-- When `#Δ` is a unit of `O`, the image of the projector `e_ω` is the `ω`-component. -/
theorem range_charProjector_eq_charComponent (hΔ : IsUnit (Nat.card Δ : O)) :
    LinearMap.range ((tensorGaloisRep K p O ρ hρ).charProjector ι ω).toLinearMap =
      charComponent K p O ρ hρ ι ω :=
  (tensorGaloisRep K p O ρ hρ).range_charProjector ι ω hΔ

/-- **Projectors of distinct characters kill each other's components.** Over a domain, the
projector `e_ω` vanishes on the `η`-component of every character `η ≠ ω`. -/
theorem charProjector_apply_of_mem_charComponent_of_ne [IsDomain O] {η : Δ →* Oˣ} (hωη : ω ≠ η)
    {x : O ⊗[ℤ_[p]] principalUnitNormLimit K p} (hx : x ∈ charComponent K p O ρ hρ ι η) :
    (tensorGaloisRep K p O ρ hρ).charProjector ι ω x = 0 :=
  (tensorGaloisRep K p O ρ hρ).charProjector_apply_of_mem_of_ne ι hωη hx

/-- **The projector `e_ω` commutes with the projections.** The level-`n` projection of `e_ω x` is
the character projector of the level-`n` action through `ρ n ∘ ι`, applied to the level-`n`
projection of `x`. -/
theorem tensorProj_charProjector (n : ℕ) (x : O ⊗[ℤ_[p]] principalUnitNormLimit K p) :
    tensorProj K p O n ((tensorGaloisRep K p O ρ hρ).charProjector ι ω x) =
      Representation.asAlgebraHom
        ((Representation.baseChange O (principalUnitGaloisRep F (K n) p).toRepresentation).comp
          ((ρ n).comp ι)) (charIdempotent ω) (tensorProj K p O n x) := by
  rw [Representation.asAlgebraHom_charIdempotent, ContRepresentation.charProjector_apply]
  simp [tensorProj_tensorGaloisRep]

end Projector

section Levelwise

variable (O : Type u) [CommRing O] [Algebra ℤ_[p] O] [Module.Free ℤ_[p] O]
  [Module.Finite ℤ_[p] O]
  (ρ : ∀ n, G →* (K n ≃ₐ[F] K n))
  (hρ : ∀ n g x, ρ (n + 1) g (algebraMap (K n) (K (n + 1)) x) =
    algebraMap (K n) (K (n + 1)) (ρ n g x))
  {Δ : Type*} [Monoid Δ] (ι : Δ →* G) (ω : Δ →* Oˣ)

/-- **Membership in the `ω`-component is detected levelwise.** For finite free `O`, a family with
coefficients lies in the `ω`-component exactly when each of its projections lies in the
`ω`-component of the principal units of that level with coefficients, for the action through
`ρ n ∘ ι`. -/
theorem mem_charComponent_iff_forall_tensorProj {x : O ⊗[ℤ_[p]] principalUnitNormLimit K p} :
    x ∈ charComponent K p O ρ hρ ι ω ↔ ∀ n, tensorProj K p O n x ∈
      Representation.charEigenspace
        ((Representation.baseChange O (principalUnitGaloisRep F (K n) p).toRepresentation).comp
          ((ρ n).comp ι)) ω := by
  simp only [mem_charComponent_iff, Representation.mem_charEigenspace_iff, MonoidHom.comp_apply]
  refine ⟨fun h n d ↦ ?_, fun h d ↦ tensor_ext K p O fun n ↦ ?_⟩
  · rw [← tensorProj_tensorGaloisRep K p O ρ hρ, h d, map_smul]
  · rw [tensorProj_tensorGaloisRep, h n d, map_smul]

/-- **Norm-compatible families of `ω`-components.** For finite free `O`, a norm-compatible family
whose level-`n` coordinate lies in the `ω`-component of that level for every `n` gives an element
of the `ω`-component. -/
theorem tensorOfFamily_mem_charComponent (u : ∀ n, O ⊗[ℤ_[p]] Additive (unitFiltration (K n) 1))
    (hu : ∀ n, (principalUnitNormLinear (K n) (K (n + 1)) p).toLinearMap.baseChange O (u (n + 1)) =
      u n)
    (hω : ∀ n, u n ∈
      Representation.charEigenspace
        ((Representation.baseChange O (principalUnitGaloisRep F (K n) p).toRepresentation).comp
          ((ρ n).comp ι)) ω) :
    tensorOfFamily K p O u hu ∈ charComponent K p O ρ hρ ι ω :=
  (mem_charComponent_iff_forall_tensorProj K p O ρ hρ ι ω).2 fun n ↦ by
    rw [tensorProj_tensorOfFamily]
    exact hω n

end Levelwise

end PrincipalUnitNormLimit

end TauCeti
