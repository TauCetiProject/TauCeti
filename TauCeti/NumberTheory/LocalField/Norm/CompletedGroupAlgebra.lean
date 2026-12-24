/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.NumberTheory.LocalField.Norm.CharComponent
public import TauCeti.NumberTheory.LocalField.Norm.GaloisAction
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.BaseChange
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.ContRepresentation
import Mathlib.Topology.Algebra.Module.Compact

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

The same holds with coefficients. Let `O` be a finite free `ℤ_[p]`-algebra carrying its
`ℤ_[p]`-module topology, such as the integers of an unramified extension of `ℚ_[p]`. Then the
families with coefficients `O ⊗[ℤ_[p]] lim U¹(K n)` form a compact `O`-module, and the Galois
action with coefficients `TauCeti.PrincipalUnitNormLimit.tensorGaloisRep` extends to the completed
group algebra `O[[G]]` (`TauCeti.PrincipalUnitNormLimit.tensorCompletedGroupAlgebraModule`). This
action extends the `ℤ_[p][[G]]`-action: the image of `x ∈ ℤ_[p][[G]]` in `O[[G]]` sends `a ⊗ u` to
`a ⊗ (x • u)`. Its level projections are computed by the finite group rings `O[G ⧸ U]`. When a
finite group `Δ` maps to the centre of `G`, the `ω`-component of a character `ω : Δ →* Oˣ` is an
`O[[G]]`-submodule, and the character projector `e_ω` onto it is `O[[G]]`-linear. In the
Lubin–Tate tower of Burungale, Kobayashi and Ota, with `O` the integers of the unramified quadratic
extension `Φ` of `ℚ_[p]` and `G` the abelian Galois group `Gal(Φ_∞/Φ)`, this is the action of
`O[[G]]` on their module of local units.

## Main definitions

* `TauCeti.PrincipalUnitNormLimit.completedGroupAlgebraModule`: the `ℤ_[p][[G]]`-module
  structure on the norm-compatible principal-unit families.
* `TauCeti.PrincipalUnitNormLimit.tensorCompletedGroupAlgebraModule`: the `O[[G]]`-module
  structure on the norm-compatible principal-unit families with coefficients.
* `TauCeti.PrincipalUnitNormLimit.charComponentCompletedGroupAlgebraSubmodule`: the
  `ω`-component as an `O[[G]]`-submodule.

## Main results

* `TauCeti.isCompactModule_principalUnitNormLimit`: the norm limit is a compact `ℤ_[p]`-module.
* `TauCeti.PrincipalUnitNormLimit.completedGroupAlgebraModule_of_smul`: a group element acts as
  it does through the Galois action.
* `TauCeti.PrincipalUnitNormLimit.proj_smul`: the level projections of the completed action are
  the actions of the finite group rings `ℤ_[p][G ⧸ U]`.
* `TauCeti.PrincipalUnitNormLimit.tensorCompletedGroupAlgebraModule_of_smul`: a group element
  acts on the families with coefficients as it does through the Galois action.
* `TauCeti.PrincipalUnitNormLimit.mapRingHom_smul_tmul`: the `O[[G]]`-action extends the
  `ℤ_[p][[G]]`-action.
* `TauCeti.PrincipalUnitNormLimit.tensorProj_smul`: the level projections of the completed action
  with coefficients are the actions of the finite group rings `O[G ⧸ U]`.
* `TauCeti.PrincipalUnitNormLimit.smul_mem_charComponent` and
  `TauCeti.PrincipalUnitNormLimit.charProjector_smul`: the `ω`-component is `O[[G]]`-stable and
  the projector onto it is `O[[G]]`-linear.

## References

* A. A. Burungale, S. Kobayashi and K. Ota, *Rubin's conjecture on local units in the
  anticyclotomic tower at inert primes*, Annals of Mathematics 194 (2021), §2.
* L. Ribes and P. Zalesskii, *Profinite Groups*, Section 5.3.
-/

public section

noncomputable section

open TensorProduct ValuativeRel IsLocalRing IsNonarchimedeanLocalField TauCeti.completedGroupAlgebra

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

variable (O : Type*) [CommRing O] [Algebra ℤ_[p] O] [TopologicalSpace O]
  [IsModuleTopology ℤ_[p] O] [Module.Free ℤ_[p] O] [Module.Finite ℤ_[p] O]

/-- **The norm limit with coefficients is a compact `O`-module** for a finite free `ℤ_[p]`-algebra
`O` carrying its `ℤ_[p]`-module topology. -/
theorem isCompactModule_tensorPrincipalUnitNormLimit :
    IsCompactModule O (O ⊗[ℤ_[p]] principalUnitNormLimit K p) :=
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

/-! ### Coefficients in a finite free `ℤ_[p]`-algebra -/

/-- **The Galois action with coefficients extends to the completed group algebra `O[[G]]`.** For a
compact group `G` acting on the tower through locally constant homomorphisms `ρ n`, and a finite
free `ℤ_[p]`-algebra `O` with its `ℤ_[p]`-module topology, the norm-compatible principal-unit
families with coefficients form a topological module over `O[[G]]`, in which a group element acts
through `TauCeti.PrincipalUnitNormLimit.tensorGaloisRep`. It is a definition rather than an
instance, introduced with `letI := tensorCompletedGroupAlgebraModule K p O ρ hρ hc`. -/
@[instance_reducible]
def tensorCompletedGroupAlgebraModule :
    Module (completedGroupAlgebra O G) (O ⊗[ℤ_[p]] principalUnitNormLimit K p) :=
  have := IsModuleTopology.toContinuousAdd ℤ_[p] O
  have := Module.Finite.compactSpace ℤ_[p] O
  (tensorGaloisRep K p O ρ hρ).completedGroupAlgebraModule
    (continuous_uncurry_tensorGaloisRep K p O ρ hρ hc)
    (isCompactModule_tensorPrincipalUnitNormLimit K p O)

/-- **A group element acts through the Galois action with coefficients**:
`of O G g • x = tensorGaloisRep g x`. -/
theorem tensorCompletedGroupAlgebraModule_of_smul (g : G)
    (x : O ⊗[ℤ_[p]] principalUnitNormLimit K p) :
    letI := tensorCompletedGroupAlgebraModule K p O ρ hρ hc
    of O G g • x = tensorGaloisRep K p O ρ hρ g x :=
  have := IsModuleTopology.toContinuousAdd ℤ_[p] O
  have := Module.Finite.compactSpace ℤ_[p] O
  (tensorGaloisRep K p O ρ hρ).completedGroupAlgebraModule_of_smul _ _ g x

/-- The `O[[G]]`-module structure extends the `O`-module structure of the norm limit with
coefficients. -/
theorem isScalarTower_tensorCompletedGroupAlgebraModule :
    letI := tensorCompletedGroupAlgebraModule K p O ρ hρ hc
    IsScalarTower O (completedGroupAlgebra O G) (O ⊗[ℤ_[p]] principalUnitNormLimit K p) :=
  have := IsModuleTopology.toContinuousAdd ℤ_[p] O
  have := Module.Finite.compactSpace ℤ_[p] O
  (tensorGaloisRep K p O ρ hρ).isScalarTower_completedGroupAlgebraModule _ _

/-- The `O[[G]]`-module structure on the norm limit with coefficients is topological. -/
theorem continuousSMul_tensorCompletedGroupAlgebraModule :
    letI := tensorCompletedGroupAlgebraModule K p O ρ hρ hc
    ContinuousSMul (completedGroupAlgebra O G) (O ⊗[ℤ_[p]] principalUnitNormLimit K p) :=
  have := IsModuleTopology.toContinuousAdd ℤ_[p] O
  have := Module.Finite.compactSpace ℤ_[p] O
  (tensorGaloisRep K p O ρ hρ).continuousSMul_completedGroupAlgebraModule _ _

/-- **The completed action with coefficients extends the completed action.** An element `x` of
`ℤ_[p][[G]]`, mapped to `O[[G]]` coefficientwise, acts on `a ⊗ u` by `a ⊗ (x • u)`. -/
theorem mapRingHom_smul_tmul (x : completedGroupAlgebra ℤ_[p] G) (a : O)
    (u : principalUnitNormLimit K p) :
    letI := tensorCompletedGroupAlgebraModule K p O ρ hρ hc
    letI := completedGroupAlgebraModule K p ρ hρ hc
    mapRingHom G (algebraMap ℤ_[p] O) x • (a ⊗ₜ[ℤ_[p]] u) = a ⊗ₜ (x • u) := by
  have := IsModuleTopology.toContinuousAdd ℤ_[p] O
  let _ := tensorCompletedGroupAlgebraModule K p O ρ hρ hc
  have := isScalarTower_tensorCompletedGroupAlgebraModule K p O ρ hρ hc
  have := continuousSMul_tensorCompletedGroupAlgebraModule K p O ρ hρ hc
  let _ := completedGroupAlgebraModule K p ρ hρ hc
  have := isScalarTower_completedGroupAlgebraModule K p ρ hρ hc
  have := continuousSMul_completedGroupAlgebraModule K p ρ hρ hc
  have hφ : Continuous (algebraMap ℤ_[p] O) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap ℤ_[p] O)
  have ht : Continuous fun v : principalUnitNormLimit K p ↦ a ⊗ₜ[ℤ_[p]] v :=
    continuous_contractionTopology_iff.mpr fun φ ↦ by
      simpa using continuous_const_smul (φ a)
  -- Both sides are continuous and `ℤ_[p]`-linear in `x`, and they agree on the group elements.
  let f : completedGroupAlgebra ℤ_[p] G →ₗ[ℤ_[p]] O ⊗[ℤ_[p]] principalUnitNormLimit K p :=
    { toFun y := mapRingHom G (algebraMap ℤ_[p] O) y • (a ⊗ₜ[ℤ_[p]] u)
      map_add' y z := by rw [map_add, add_smul]
      map_smul' r y := by
        rw [Algebra.smul_def, map_mul, mapRingHom_algebraMap, mul_smul, algebraMap_smul,
          algebraMap_smul, RingHom.id_apply] }
  let g : completedGroupAlgebra ℤ_[p] G →ₗ[ℤ_[p]] O ⊗[ℤ_[p]] principalUnitNormLimit K p :=
    TensorProduct.mk ℤ_[p] O _ a ∘ₗ LinearMap.id.smulRight u
  have := linearMap_ext_of_continuous (f := f) (g := g)
    ((continuous_mapRingHom hφ).smul continuous_const)
    (ht.comp (continuous_id.smul continuous_const)) fun γ ↦ by
      simp [f, g, tensorCompletedGroupAlgebraModule_of_smul, completedGroupAlgebraModule_of_smul]
  exact LinearMap.congr_fun this x

/-- **The level projections of the completed action with coefficients.** If the open normal
subgroup `U` of `G` acts trivially on `K n`, then the level-`n` coordinate of `x • u` is the finite
sum over `G ⧸ U` of the coefficients of the image of `x` in `O[G ⧸ U]` times the Galois conjugates,
tensored with `O`, of the level-`n` coordinate of `u`. -/
theorem tensorProj_smul (n : ℕ) (U : OpenNormalSubgroup G) [Fintype (G ⧸ U.toSubgroup)]
    (hU : U.toSubgroup ≤ (ρ n).ker) (x : completedGroupAlgebra O G)
    (u : O ⊗[ℤ_[p]] principalUnitNormLimit K p) :
    letI := tensorCompletedGroupAlgebraModule K p O ρ hρ hc
    tensorProj K p O n (x • u) =
      ∑ g : G ⧸ U.toSubgroup, (completedGroupAlgebra.proj O G U x).coeff g •
        Representation.baseChange O (principalUnitGaloisRep F (K n) p).toRepresentation
          (QuotientGroup.lift U.toSubgroup (ρ n) hU g) (tensorProj K p O n u) := by
  have := IsModuleTopology.toContinuousAdd ℤ_[p] O
  have := Module.Finite.compactSpace ℤ_[p] O
  let τ := (Representation.baseChange O (principalUnitGaloisRep F (K n) p).toRepresentation).comp
    (ρ n)
  have hτ : U.toSubgroup ≤ τ.ker := hU.trans fun g hg ↦ by simp_all [τ]
  rw [(tensorGaloisRep K p O ρ hρ).map_smul_eq_lift_proj _ _ (tensorProj K p O n) τ
    (fun g v ↦ tensorProj_tensorGaloisRep K p O ρ hρ n g v) U hτ,
    MonoidAlgebra.lift_apply_eq_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  rw [QuotientGroup.lift_mk, QuotientGroup.lift_mk, LinearMap.smul_apply, MonoidHom.comp_apply]

/-- **Character components are `O[[G]]`-stable.** If the image of `ι : Δ →* G` is central in `G`,
for instance when `G` is commutative, then the `ω`-component of the norm limit with coefficients
is stable under the completed group algebra `O[[G]]`. -/
theorem smul_mem_charComponent {Δ : Type*} [Monoid Δ] {ι : Δ →* G} {ω : Δ →* Oˣ}
    (hι : ∀ g d, Commute g (ι d)) (x : completedGroupAlgebra O G)
    {u : O ⊗[ℤ_[p]] principalUnitNormLimit K p} (hu : u ∈ charComponent K p O ρ hρ ι ω) :
    letI := tensorCompletedGroupAlgebraModule K p O ρ hρ hc
    x • u ∈ charComponent K p O ρ hρ ι ω :=
  have := IsModuleTopology.toContinuousAdd ℤ_[p] O
  have := Module.Finite.compactSpace ℤ_[p] O
  (tensorGaloisRep K p O ρ hρ).smul_mem_completedGroupAlgebraModule _ _
    (isClosed_charComponent K p O ρ hρ ι ω)
    (fun g _ hv ↦ tensorGaloisRep_mem_charComponent K p O ρ hρ ι ω (hι g) hv) x hu

/-- **The `ω`-component as an `O[[G]]`-module.** If the image of `ι : Δ →* G` is central in `G`,
the `ω`-component `TauCeti.PrincipalUnitNormLimit.charComponent` of the norm limit with
coefficients is an `O[[G]]`-submodule for the completed action
`TauCeti.PrincipalUnitNormLimit.tensorCompletedGroupAlgebraModule`. -/
def charComponentCompletedGroupAlgebraSubmodule {Δ : Type*} [Monoid Δ] (ι : Δ →* G)
    (ω : Δ →* Oˣ) (hι : ∀ g d, Commute g (ι d)) :
    letI := tensorCompletedGroupAlgebraModule K p O ρ hρ hc
    Submodule (completedGroupAlgebra O G) (O ⊗[ℤ_[p]] principalUnitNormLimit K p) :=
  letI := tensorCompletedGroupAlgebraModule K p O ρ hρ hc
  { (charComponent K p O ρ hρ ι ω).toAddSubmonoid with
    smul_mem' x _ hu := smul_mem_charComponent K p O ρ hρ hc hι x hu }

/-- The `O[[G]]`-submodule `charComponentCompletedGroupAlgebraSubmodule` has the same elements as
the `ω`-component. -/
@[simp]
theorem mem_charComponentCompletedGroupAlgebraSubmodule_iff {Δ : Type*} [Monoid Δ] {ι : Δ →* G}
    {ω : Δ →* Oˣ} (hι : ∀ g d, Commute g (ι d)) {u : O ⊗[ℤ_[p]] principalUnitNormLimit K p} :
    letI := tensorCompletedGroupAlgebraModule K p O ρ hρ hc
    u ∈ charComponentCompletedGroupAlgebraSubmodule K p O ρ hρ hc ι ω hι ↔
      u ∈ charComponent K p O ρ hρ ι ω :=
  Iff.rfl

/-- **The projector `e_ω` is `O[[G]]`-linear.** If the image of `ι : Δ →* G` is central in `G`,
then the character projector `e_ω` of the Galois action with coefficients satisfies
`e_ω (x • u) = x • e_ω u` for every `x ∈ O[[G]]`. -/
theorem charProjector_smul {Δ : Type*} [Group Δ] [Fintype Δ] {ι : Δ →* G} (ω : Δ →* Oˣ)
    (hι : ∀ g d, Commute g (ι d)) (x : completedGroupAlgebra O G)
    (u : O ⊗[ℤ_[p]] principalUnitNormLimit K p) :
    letI := tensorCompletedGroupAlgebraModule K p O ρ hρ hc
    (tensorGaloisRep K p O ρ hρ).charProjector ι ω (x • u) =
      x • (tensorGaloisRep K p O ρ hρ).charProjector ι ω u :=
  have := IsModuleTopology.toContinuousAdd ℤ_[p] O
  have := Module.Finite.compactSpace ℤ_[p] O
  (tensorGaloisRep K p O ρ hρ).map_smul_completedGroupAlgebraModule _ _ _
    (continuous_uncurry_tensorGaloisRep K p O ρ hρ hc)
    (isCompactModule_tensorPrincipalUnitNormLimit K p O)
    ⟨(tensorGaloisRep K p O ρ hρ).charProjector ι ω, fun g ↦ ContinuousLinearMap.ext fun v ↦
      (tensorGaloisRep K p O ρ hρ).charProjector_apply_of_forall_commute ι ω (hι g) v⟩ x u

end PrincipalUnitNormLimit

end TauCeti
