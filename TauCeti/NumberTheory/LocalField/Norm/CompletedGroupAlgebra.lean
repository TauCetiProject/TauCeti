/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.NumberTheory.LocalField.Norm.GaloisAction
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.ContRepresentation

/-!
# Norm-compatible principal units as modules over the completed group algebra

Let `K 0 → K 1 → ⋯` be a tower of local fields of residue characteristic `p` over a local field
`F`, and let a compact group `G` act on it through a compatible family of locally constant
homomorphisms `ρ n : G →* (K n ≃ₐ[F] K n)`, for instance the restrictions of the Galois group of
the union of the tower. The module `lim U¹(K n)` of norm-compatible principal-unit families is a
compact `ℤ_[p]`-module (`TauCeti.isCompactModule_principalUnitNormLimit`), and `G` acts on it
coordinatewise and jointly continuously (`TauCeti.PrincipalUnitNormLimit.galoisRep`). So the
Galois action extends to the completed group algebra `ℤ_[p][[G]]`, the Iwasawa algebra of `G`
(`TauCeti.PrincipalUnitNormLimit.completedGroupAlgebraModule`). This is the structure through
which Iwasawa theory studies local units: in the Lubin–Tate tower of Burungale, Kobayashi and Ota
it makes the norm-compatible principal units a module over `ℤ_p[[Gal(Φ_∞/Φ)]]`.

The level-`n` coordinate of `x • u` is computed by a finite group ring: if `U` is an open normal
subgroup of `G` acting trivially on `K n`, then it is the action of the image of `x` in
`ℤ_[p][G ⧸ U]` on the coordinate `u n`, through the Galois action of `G ⧸ U` on `U¹(K n)`
(`TauCeti.PrincipalUnitNormLimit.proj_smul`). The closed `G`-stable submodules, such as the
character components of the action of a finite subgroup central in `G` (for instance when `G`
is abelian), are `ℤ_[p][[G]]`-submodules
(`ContRepresentation.smul_mem_completedGroupAlgebraModule`).

## Main definitions

* `TauCeti.PrincipalUnitNormLimit.completedGroupAlgebraModule`: the `ℤ_[p][[G]]`-module
  structure on the norm-compatible principal-unit families.

## Main results

* `TauCeti.isCompactModule_principalUnitNormLimit`: the norm limit is a compact `ℤ_[p]`-module.
* `TauCeti.PrincipalUnitNormLimit.completedGroupAlgebraModule_of_smul`: a group element acts as
  it does through the Galois action.
* `TauCeti.PrincipalUnitNormLimit.proj_smul`: the level projections of the completed action are
  the actions of the finite group rings `ℤ_[p][G ⧸ U]`.

## References

* A. A. Burungale, S. Kobayashi and K. Ota, *Rubin's conjecture on local units in the
  anticyclotomic tower at inert primes*, Annals of Mathematics 194 (2021), §2.
* L. Ribes and P. Zalesskii, *Profinite Groups*, Section 5.3.
-/

public section

noncomputable section

open ValuativeRel IsLocalRing IsNonarchimedeanLocalField TauCeti.completedGroupAlgebra

namespace TauCeti

variable (K : ℕ → Type*) [∀ n, Field (K n)] [∀ n, ValuativeRel (K n)]
  [∀ n, TopologicalSpace (K n)] [∀ n, IsNonarchimedeanLocalField (K n)]
  [∀ n, Algebra (K n) (K (n + 1))] [∀ n, ValuativeExtension (K n) (K (n + 1))]
  (p : ℕ) [Fact p.Prime] [∀ n, CharP 𝓀[K n] p]

/-- **The norm limit is a compact `ℤ_[p]`-module**: a compact, totally disconnected topological
group with continuous `ℤ_[p]`-action. -/
theorem isCompactModule_principalUnitNormLimit :
    IsCompactModule ℤ_[p] (principalUnitNormLimit K p) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [∀ n, Algebra F (K n)] [∀ n, ValuativeExtension F (K n)]
  {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [SeparatelyContinuousMul G]
  (ρ : ∀ n, G →* (K n ≃ₐ[F] K n))
  (hρ : ∀ n g x, ρ (n + 1) g (algebraMap (K n) (K (n + 1)) x) =
    algebraMap (K n) (K (n + 1)) (ρ n g x))
  (hc : ∀ n, IsLocallyConstant (ρ n))

namespace PrincipalUnitNormLimit

/-- **The Galois action on norm-compatible principal units extends to the completed group
algebra.** For a compact group `G` acting on the tower through locally constant homomorphisms
`ρ n`, the norm-compatible principal-unit families form a topological module over `ℤ_[p][[G]]`,
in which a group element acts through `TauCeti.PrincipalUnitNormLimit.galoisRep`. It is a
definition rather than an instance, introduced with
`letI := completedGroupAlgebraModule K p ρ hρ hc`. -/
@[instance_reducible]
def completedGroupAlgebraModule :
    Module (completedGroupAlgebra ℤ_[p] G) (principalUnitNormLimit K p) :=
  (galoisRep K p ρ hρ).completedGroupAlgebraModule (continuous_uncurry_galoisRep K p ρ hρ hc)
    (isCompactModule_principalUnitNormLimit K p)

/-- **A group element acts through the Galois action**: `of ℤ_[p] G g • u = galoisRep g u`. -/
theorem completedGroupAlgebraModule_of_smul (g : G) (u : principalUnitNormLimit K p) :
    letI := completedGroupAlgebraModule K p ρ hρ hc
    of ℤ_[p] G g • u = galoisRep K p ρ hρ g u :=
  (galoisRep K p ρ hρ).completedGroupAlgebraModule_of_smul _ _ g u

/-- The `ℤ_[p][[G]]`-module structure extends the `ℤ_[p]`-module structure of the norm limit. -/
theorem isScalarTower_completedGroupAlgebraModule :
    letI := completedGroupAlgebraModule K p ρ hρ hc
    IsScalarTower ℤ_[p] (completedGroupAlgebra ℤ_[p] G) (principalUnitNormLimit K p) :=
  (galoisRep K p ρ hρ).isScalarTower_completedGroupAlgebraModule _ _

/-- The `ℤ_[p][[G]]`-module structure on the norm limit is topological. -/
theorem continuousSMul_completedGroupAlgebraModule :
    letI := completedGroupAlgebraModule K p ρ hρ hc
    ContinuousSMul (completedGroupAlgebra ℤ_[p] G) (principalUnitNormLimit K p) :=
  (galoisRep K p ρ hρ).continuousSMul_completedGroupAlgebraModule _ _

/-- **The level projections of the completed action.** If the open normal subgroup `U` of `G`
acts trivially on `K n`, then the level-`n` coordinate of `x • u` is the finite sum over
`G ⧸ U` of the coefficients of the image of `x` in `ℤ_[p][G ⧸ U]` times the Galois conjugates of
the coordinate `u n`. -/
theorem proj_smul (n : ℕ) (U : OpenNormalSubgroup G) [Fintype (G ⧸ U.toSubgroup)]
    (hU : U.toSubgroup ≤ (ρ n).ker) (x : completedGroupAlgebra ℤ_[p] G)
    (u : principalUnitNormLimit K p) :
    letI := completedGroupAlgebraModule K p ρ hρ hc
    proj K p n (x • u) = ∑ g : G ⧸ U.toSubgroup, (completedGroupAlgebra.proj ℤ_[p] G U x).coeff g •
      principalUnitGaloisRep F (K n) p (QuotientGroup.lift U.toSubgroup (ρ n) hU g)
        (proj K p n u) := by
  let τ := ((principalUnitGaloisRep F (K n) p).toRepresentation).comp (ρ n)
  -- `τ` acts through `principalUnitGaloisRep` by definition of `toRepresentation`.
  have τ_apply (g : G) (v) : τ g v = principalUnitGaloisRep F (K n) p (ρ n g) v := rfl
  have hτ : U.toSubgroup ≤ τ.ker := hU.trans fun g hg ↦ by simp_all [τ]
  rw [(galoisRep K p ρ hρ).map_smul_eq_lift_proj _ _ (proj K p n) τ
    (fun g v ↦ proj_galoisRep_apply K p ρ hρ g v n) U hτ, MonoidAlgebra.lift_apply_eq_sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  rw [QuotientGroup.lift_mk, QuotientGroup.lift_mk, LinearMap.smul_apply, τ_apply]

end PrincipalUnitNormLimit

end TauCeti
