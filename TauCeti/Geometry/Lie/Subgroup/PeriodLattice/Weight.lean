/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.PeriodLattice
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Analysis.SpecialFunctions.Complex.UnitaryAddChar
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Subgroup.Torus.Root.Coroot

/-!
# Weights of characters of commutative subgroups and duality with the period lattice

Let `K` be a closed commutative subgroup of a finite-dimensional real Lie group `G`, such as a
torus of a nonabelian compact group, with Lie algebra `𝔨 ⊆ 𝔤`
(`TauCeti.Lie.lieSubalgebraOfSubgroup`). Elements of `𝔨` bracket to zero and exponentiate into
`K`, so `X ↦ exp X` is a continuous homomorphism `𝔨 → K`
(`TauCeti.Lie.lieExpAddMonoidHomToSubgroup`). For a continuous character `χ : K → S¹` the
composite `X ↦ χ (exp X)` is then a continuous unitary character of the vector space `𝔨`, hence of
the form `X ↦ e^{i α(X)}` for a unique real-linear functional `α` on `𝔨`. This is the **real
weight** `α_χ = (1/i) dχ` of `χ` (`TauCeti.Lie.lieWeightOfSubgroup`), characterized by

`χ (exp X) = Circle.exp (α_χ X)`

(`TauCeti.Lie.apply_lieExp_eq_circleExp_lieWeightOfSubgroup`,
`TauCeti.Lie.eq_lieWeightOfSubgroup`), with the circle period `2π` of `Circle.exp t = e^{it}`.

Weights are additive in the character, and take integer values on the period lattice
`Λ_ℤ(K) = {X ∈ 𝔨 | exp(2π X) = 1}` (`TauCeti.Lie.periodLatticeOfSubgroup`), since `χ` is trivial
on `exp(2π X) = 1`. When `K` is moreover connected, for instance a torus, `exp : 𝔨 → K` is
surjective, so a character is determined by its weight
(`TauCeti.Lie.lieWeightOfSubgroup_injective`). It is also an open map, by the open mapping theorem
for locally compact groups, so `K` carries the quotient topology of `𝔨 / ker(exp)`. Hence every
functional `α` taking integer values on `Λ_ℤ(K)` is the weight of a character: `e^{i α}` kills the
kernel `2π Λ_ℤ(K)` of `exp` and descends continuously to `K`
(`TauCeti.Lie.exists_lieWeightOfSubgroup_eq`). Together,

`{α_χ | χ : K → S¹} = {α ∈ 𝔨* | α(Λ_ℤ(K)) ⊆ ℤ}`

(`TauCeti.Lie.range_lieWeightOfSubgroup`): the character group of a torus `T ⊆ G` is the lattice
dual to its integral cocharacter lattice, read inside the Lie algebra of the ambient group. For a
commutative ambient group this is `ContinuousMonoidHom.range_lieWeight`.

The weights are natural. For closed commutative subgroups `K' ≤ K`, the weight of the restriction
of `χ` to `K'` is the restriction of `α_χ` to `𝔨'`
(`TauCeti.Lie.lieWeightOfSubgroup_comp_inclusion`), so restriction of characters is dual to the
inclusion of Lie algebras. More generally, the weight of the pullback of a character along a
continuous homomorphism `K → K'` intertwining the exponentials with a linear map `L : 𝔨 → 𝔨'` is
`α_χ ∘ L` (`TauCeti.Lie.lieWeightOfSubgroup_comp`).
For a smooth homomorphism `f : G → G'` with bijective Lie map, such as a central isogeny, a closed
commutative `T' ≤ G'` and `T = f⁻¹(T')`, the map `L` is the restriction `e : 𝔱 ≃ 𝔱'` of the Lie
map of `f`, whose effect on period lattices is
`TauCeti.Lie.relIndex_map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup`.

## Main definitions

* `TauCeti.Lie.lieExpAddMonoidHomToSubgroup hK`: the exponential `𝔨 → K` of a closed commutative
  subgroup, as an additive homomorphism to `K` written additively.
* `TauCeti.Lie.lieWeightOfSubgroup hK χ`: the real weight `α_χ ∈ 𝔨*` of a continuous character
  `χ : K → S¹`.

## Main results

* `TauCeti.Lie.isOpenMap_lieExpAddMonoidHomToSubgroup`: for connected `K`, `exp : 𝔨 → K` is an
  open surjection.
* `TauCeti.Lie.apply_lieExp_eq_circleExp_lieWeightOfSubgroup`, `TauCeti.Lie.eq_lieWeightOfSubgroup`:
  the defining identity `χ (exp X) = Circle.exp (α_χ X)` and uniqueness of the weight.
* `TauCeti.Lie.lieWeightOfSubgroup_mul`: weights are additive.
* `TauCeti.Lie.exists_lieWeightOfSubgroup_apply_eq_intCast`: weights take integer values on the
  period lattice.
* `TauCeti.Lie.lieWeightOfSubgroup_injective`, `TauCeti.Lie.range_lieWeightOfSubgroup`: for
  connected `K`, characters correspond exactly to the functionals taking integer values on the
  period lattice.
* `TauCeti.Lie.lieWeightOfSubgroup_comp`, `TauCeti.Lie.lieWeightOfSubgroup_comp_inclusion`:
  naturality of weights, and restriction of characters to a smaller subgroup.

## References

* B. Conrad and C. Landesman, *Compact Lie Groups*, Appendix R, § R.1 (the character and
  cocharacter lattices of a torus and their duality).
* D. Bump, *Lie Groups*, 2nd ed., Springer GTM 225 (2013), Chapter 15 (Tori).
-/

public section

noncomputable section

open Module (Dual)
open Real
open scoped ContDiff Manifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- The Lie algebra is finite-dimensional; a local instance for this file. -/
local instance : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  finiteDimensional_leftInvariantDerivation
    (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))

/-! ### The exponential of a closed commutative subgroup -/

section Exp

variable {K : Subgroup G} (hK : IsClosed (K : Set G)) [IsMulCommutative K]

/-- The exponential `𝔨 → K` of a closed commutative subgroup `K`, as a homomorphism from the
additive group of its Lie algebra `𝔨` to `K` written additively. -/
def lieExpAddMonoidHomToSubgroup :
    (lieSubalgebraOfSubgroup (I := I) K).toSubmodule →+ Additive K where
  toFun X := Additive.ofMul ⟨lieExp (I := I) (X : LeftInvariantDerivation I G),
    lieExp_mem_of_mem_lieSubalgebraOfSubgroup hK ((LieSubalgebra.mem_toSubmodule _).1 X.property)⟩
  map_zero' := by
    rw [← ofMul_one]
    exact congrArg Additive.ofMul (Subtype.ext (lieExp_zero (I := I) (G := G)))
  map_add' X Y := by
    rw [← ofMul_mul]
    refine congrArg Additive.ofMul (Subtype.ext ?_)
    rw [Subgroup.coe_mul]
    exact (congrArg (lieExp (I := I)) (Submodule.coe_add X Y)).trans (lieExp_add_of_lie_eq_zero
      (lie_eq_zero_of_mem_lieSubalgebraOfSubgroup X.property Y.property))

/-- The exponential of a closed commutative subgroup is the exponential of `G`. -/
@[simp]
theorem coe_toMul_lieExpAddMonoidHomToSubgroup
    (X : (lieSubalgebraOfSubgroup (I := I) K).toSubmodule) :
    ((lieExpAddMonoidHomToSubgroup hK X).toMul : G) =
      lieExp (I := I) (X : LeftInvariantDerivation I G) :=
  (rfl)

theorem continuous_lieExpAddMonoidHomToSubgroup :
    Continuous (lieExpAddMonoidHomToSubgroup (I := I) hK) :=
  continuous_ofMul.comp (Continuous.subtype_mk
    ((contMDiff_lieExp (I := I) (G := G)).continuous.comp continuous_subtypeVal) _)

/-- The exponential of a closed connected commutative subgroup is surjective. -/
theorem lieExpAddMonoidHomToSubgroup_surjective (hconn : IsPreconnected (K : Set G)) :
    Function.Surjective (lieExpAddMonoidHomToSubgroup (I := I) hK) := by
  intro k
  have hk : (k.toMul : G) ∈ lieExp (I := I) ''
      (lieSubalgebraOfSubgroup (I := I) K : Set (LeftInvariantDerivation I G)) := by
    rw [image_lieExp_lieSubalgebraOfSubgroup_of_isPreconnected hK hconn]
    exact k.toMul.property
  obtain ⟨X, hX, hXk⟩ := hk
  exact ⟨⟨X, hX⟩, Additive.toMul.injective (Subtype.ext hXk)⟩

/-- **The exponential of a closed connected commutative subgroup is an open map**, by the open
mapping theorem for the locally compact group `K` and the `σ`-compact vector space `𝔨`. -/
theorem isOpenMap_lieExpAddMonoidHomToSubgroup (hconn : IsPreconnected (K : Set G)) :
    IsOpenMap (lieExpAddMonoidHomToSubgroup (I := I) hK) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  have : LocallyCompactSpace K := hK.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : T2Space (Additive K) := inferInstanceAs (T2Space K)
  exact AddMonoidHom.isOpenMap_of_sigmaCompact _
    (lieExpAddMonoidHomToSubgroup_surjective hK hconn) (continuous_lieExpAddMonoidHomToSubgroup hK)

end Exp

/-! ### The real weight of a character -/

section Weight

variable {K : Subgroup G} (hK : IsClosed (K : Set G)) [IsMulCommutative K]

/-- Every continuous character `χ` of a closed commutative subgroup is `e^{i α}` on the exponentials
of its Lie algebra, for a real-linear functional `α`. -/
theorem exists_apply_lieExp_eq_circleExp (χ : K →ₜ* Circle) :
    ∃ α : Dual ℝ (lieSubalgebraOfSubgroup (I := I) K).toSubmodule,
      ∀ X, χ (lieExpAddMonoidHomToSubgroup hK X).toMul = Circle.exp (α X) := by
  -- `X ↦ χ (exp X)` is a continuous unitary character of the vector space `𝔨`.
  let ψ : AddChar (lieSubalgebraOfSubgroup (I := I) K).toSubmodule ℂ :=
    { toFun := fun X ↦ (χ (lieExpAddMonoidHomToSubgroup hK X).toMul : ℂ)
      map_zero_eq_one' := by rw [map_zero, toMul_zero, map_one, Circle.coe_one]
      map_add_eq_mul' := fun X Y ↦ by rw [map_add, toMul_add, map_mul, Circle.coe_mul] }
  obtain ⟨α, hα⟩ := AddChar.exists_eq_exp_mul_I ψ
    (continuous_subtypeVal.comp ((map_continuous χ).comp
      (continuous_toMul.comp (continuous_lieExpAddMonoidHomToSubgroup hK))))
    fun X ↦ Circle.norm_coe _
  exact ⟨α.toLinearMap, fun X ↦ Circle.ext ((hα X).trans (Circle.coe_exp _).symm)⟩

/-- The **real weight** `α_χ = (1/i) dχ` of a continuous character `χ : K → S¹` of a closed
commutative subgroup `K`: the real-linear functional on the Lie algebra `𝔨` with
`χ (exp X) = Circle.exp (α_χ X)` (`apply_lieExp_eq_circleExp_lieWeightOfSubgroup`), which is unique
(`eq_lieWeightOfSubgroup`). -/
def lieWeightOfSubgroup (χ : K →ₜ* Circle) :
    Dual ℝ (lieSubalgebraOfSubgroup (I := I) K).toSubmodule :=
  (exists_apply_lieExp_eq_circleExp hK χ).choose

/-- **The defining identity of the real weight**: `χ (exp X) = Circle.exp (α_χ X)`. -/
@[simp]
theorem apply_lieExp_eq_circleExp_lieWeightOfSubgroup (χ : K →ₜ* Circle)
    (X : (lieSubalgebraOfSubgroup (I := I) K).toSubmodule) :
    χ (lieExpAddMonoidHomToSubgroup hK X).toMul = Circle.exp (lieWeightOfSubgroup hK χ X) :=
  (exists_apply_lieExp_eq_circleExp hK χ).choose_spec X

/-- **Uniqueness of the real weight.** A real-linear functional `α` with
`χ (exp X) = Circle.exp (α X)` for every `X` is the weight of `χ`. -/
theorem eq_lieWeightOfSubgroup {χ : K →ₜ* Circle}
    {α : Dual ℝ (lieSubalgebraOfSubgroup (I := I) K).toSubmodule}
    (h : ∀ X, χ (lieExpAddMonoidHomToSubgroup hK X).toMul = Circle.exp (α X)) :
    α = lieWeightOfSubgroup hK χ :=
  LinearMap.eq_of_forall_circleExp_eq fun X ↦ by
    rw [← h, apply_lieExp_eq_circleExp_lieWeightOfSubgroup]

/-- The trivial character has weight zero. -/
@[simp]
theorem lieWeightOfSubgroup_one : lieWeightOfSubgroup (I := I) hK (1 : K →ₜ* Circle) = 0 :=
  (eq_lieWeightOfSubgroup hK fun X ↦ by
    rw [LinearMap.zero_apply, Circle.exp_zero, ContinuousMonoidHom.one_toFun]).symm

/-- **Weights are additive**: the weight of a product of characters is the sum of the weights. -/
@[simp]
theorem lieWeightOfSubgroup_mul (χ ψ : K →ₜ* Circle) :
    lieWeightOfSubgroup (I := I) hK (χ * ψ) = lieWeightOfSubgroup hK χ + lieWeightOfSubgroup hK ψ :=
  (eq_lieWeightOfSubgroup hK fun X ↦ by
    rw [ContinuousMonoidHom.mul_apply, apply_lieExp_eq_circleExp_lieWeightOfSubgroup,
      apply_lieExp_eq_circleExp_lieWeightOfSubgroup, LinearMap.add_apply, Circle.exp_add]).symm

/-- The weight of the inverse character is the negative weight. -/
@[simp]
theorem lieWeightOfSubgroup_inv (χ : K →ₜ* Circle) :
    lieWeightOfSubgroup (I := I) hK χ⁻¹ = -lieWeightOfSubgroup hK χ := by
  rw [eq_neg_iff_add_eq_zero, ← lieWeightOfSubgroup_mul, inv_mul_cancel, lieWeightOfSubgroup_one]

/-- **Weights are integral on the period lattice**: `α_χ(X) ∈ ℤ` whenever `exp(2π X) = 1`. -/
theorem exists_lieWeightOfSubgroup_apply_eq_intCast (χ : K →ₜ* Circle)
    {X : (lieSubalgebraOfSubgroup (I := I) K).toSubmodule} (hX : X ∈ periodLatticeOfSubgroup K) :
    ∃ n : ℤ, lieWeightOfSubgroup hK χ X = n :=
  exists_apply_eq_intCast_of_lieExp_two_pi_smul_eq_one
    (fun _ hY ↦ exists_apply_eq_intCast_mul_of_apply_lieExp_eq_circleExp hK χ
      (apply_lieExp_eq_circleExp_lieWeightOfSubgroup hK χ) hY)
    (mem_periodLatticeOfSubgroup.1 hX)

/-- **Characters are determined by their weights** on a closed connected commutative subgroup. -/
theorem lieWeightOfSubgroup_injective (hconn : IsPreconnected (K : Set G)) :
    Function.Injective (lieWeightOfSubgroup (I := I) hK) := by
  intro χ ψ h
  ext k
  obtain ⟨X, hX⟩ := lieExpAddMonoidHomToSubgroup_surjective (I := I) hK hconn (Additive.ofMul k)
  rw [← toMul_ofMul k, ← hX, apply_lieExp_eq_circleExp_lieWeightOfSubgroup,
    apply_lieExp_eq_circleExp_lieWeightOfSubgroup, h]

/-- **Every integral functional is a weight.** On a closed connected commutative subgroup `K`, a
real-linear functional on `𝔨` taking integer values on the period lattice is the weight of a
continuous character of `K`. -/
theorem exists_lieWeightOfSubgroup_eq (hconn : IsPreconnected (K : Set G))
    {α : Dual ℝ (lieSubalgebraOfSubgroup (I := I) K).toSubmodule}
    (hα : ∀ X ∈ periodLatticeOfSubgroup K, ∃ n : ℤ, α X = n) :
    ∃ χ : K →ₜ* Circle, lieWeightOfSubgroup hK χ = α := by
  set e := lieExpAddMonoidHomToSubgroup (I := I) hK
  have he := lieExpAddMonoidHomToSubgroup_surjective (I := I) hK hconn
  let φ : (lieSubalgebraOfSubgroup (I := I) K).toSubmodule →+ Additive Circle :=
    Circle.expHom.comp α.toAddMonoidHom
  -- `e^{i α}` kills the kernel `2π Λ_ℤ(K)` of the exponential.
  have hker : e.ker ≤ φ.ker := by
    intro X hX
    obtain ⟨n, hn⟩ := hα ((2 * π)⁻¹ • X) <| mem_periodLatticeOfSubgroup.2 <| by
      rw [Submodule.coe_smul, smul_inv_smul₀ two_pi_pos.ne']
      exact congrArg Subtype.val (congrArg Additive.toMul (AddMonoidHom.mem_ker.1 hX))
    rw [map_smul, smul_eq_mul] at hn
    have hαX : α X = n * (2 * π) := by
      field_simp at hn
      linarith
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, hαX]
    exact Circle.exp_int_mul_two_pi n
  -- It descends along the quotient map `e` to a continuous homomorphism on `K`.
  let ψ : Additive K →+ Additive Circle := e.liftOfSurjective he ⟨φ, hker⟩
  have hψ (X : (lieSubalgebraOfSubgroup (I := I) K).toSubmodule) : ψ (e X) = φ X :=
    e.liftOfRightInverse_comp_apply _ _ ⟨φ, hker⟩ X
  have hcont : Continuous ψ := by
    refine ((isOpenMap_lieExpAddMonoidHomToSubgroup hK hconn).isQuotientMap
      (continuous_lieExpAddMonoidHomToSubgroup hK) he).continuous_iff.2 ?_
    rw [show ψ ∘ e = φ from funext hψ]
    exact continuous_ofMul.comp (Circle.exp.continuous.comp α.continuous_of_finiteDimensional)
  let χ : K →ₜ* Circle :=
    { toFun k := (ψ (Additive.ofMul k)).toMul
      map_one' := by rw [ofMul_one, map_zero, toMul_zero]
      map_mul' a b := by rw [ofMul_mul, map_add, toMul_add]
      continuous_toFun := continuous_toMul.comp (hcont.comp continuous_ofMul) }
  refine ⟨χ, (eq_lieWeightOfSubgroup hK fun X ↦ ?_).symm⟩
  have h := congrArg Additive.toMul (hψ X)
  rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Circle.expHom_apply,
    Function.comp_apply, toMul_ofMul] at h
  -- `χ (exp X)` is `(ψ (exp X)).toMul` by the definition of `χ`.
  exact h

/-- **The character lattice is dual to the period lattice.** On a closed connected commutative
subgroup `K`, for instance a torus, the weights of continuous characters are exactly the
real-linear functionals on `𝔨` taking integer values on the period lattice `Λ_ℤ(K)`. -/
theorem range_lieWeightOfSubgroup (hconn : IsPreconnected (K : Set G)) :
    Set.range (lieWeightOfSubgroup (I := I) hK) =
      {α : Dual ℝ (lieSubalgebraOfSubgroup (I := I) K).toSubmodule |
        ∀ X ∈ periodLatticeOfSubgroup K, ∃ n : ℤ, α X = n} := by
  ext α
  exact ⟨by rintro ⟨χ, rfl⟩ X hX; exact exists_lieWeightOfSubgroup_apply_eq_intCast hK χ hX,
    exists_lieWeightOfSubgroup_eq hK hconn⟩

end Weight

/-! ### Naturality of weights -/

section Naturality

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
  [FiniteDimensional ℝ E'] [LieGroup I' ∞ G'] [T2Space G']

/-- **Naturality of weights.** Let `g : K → K'` be a continuous homomorphism of closed commutative
subgroups of `G` and `G'` which intertwines the exponentials with a linear map `L : 𝔨 → 𝔨'`,
`g (exp X) = exp (L X)`. Then the weight of the pullback `χ ∘ g` of a character `χ` of `K'` is
`α_χ ∘ L`. For a smooth homomorphism `f : G → G'` with bijective Lie map, `K = f⁻¹(K')` and the
restriction of `f`, the map `L` is `lieSubalgebraOfSubgroupComapEquiv`
(`lieExp_lieSubalgebraOfSubgroupComapEquiv`). -/
theorem lieWeightOfSubgroup_comp {K : Subgroup G} (hK : IsClosed (K : Set G)) [IsMulCommutative K]
    {K' : Subgroup G'} (hK' : IsClosed (K' : Set G')) [IsMulCommutative K'] (g : K →ₜ* K')
    (L : (lieSubalgebraOfSubgroup (I := I) K).toSubmodule →ₗ[ℝ]
      (lieSubalgebraOfSubgroup (I := I') K').toSubmodule)
    (hg : ∀ X, g (lieExpAddMonoidHomToSubgroup hK X).toMul =
      (lieExpAddMonoidHomToSubgroup hK' (L X)).toMul)
    (χ : K' →ₜ* Circle) :
    lieWeightOfSubgroup hK (χ.comp g) = lieWeightOfSubgroup hK' χ ∘ₗ L :=
  (eq_lieWeightOfSubgroup hK fun X ↦ by
    rw [LinearMap.comp_apply, ← apply_lieExp_eq_circleExp_lieWeightOfSubgroup hK',
      ContinuousMonoidHom.comp_toFun, hg]).symm

/-- **Weights under restriction.** For closed commutative subgroups `K' ≤ K`, the weight of the
restriction of a character `χ` of `K` to `K'` is the restriction of the weight of `χ` to the Lie
algebra of `K'`: restriction of characters is dual to the inclusion of Lie algebras. -/
theorem lieWeightOfSubgroup_comp_inclusion {K K' : Subgroup G} (hK : IsClosed (K : Set G))
    (hK' : IsClosed (K' : Set G)) [IsMulCommutative K] [IsMulCommutative K'] (hle : K' ≤ K)
    (χ : K →ₜ* Circle) :
    lieWeightOfSubgroup hK' (χ.comp ⟨Subgroup.inclusion hle,
      continuous_subtypeVal.subtype_mk fun k ↦ hle k.property⟩) =
      lieWeightOfSubgroup hK χ ∘ₗ Submodule.inclusion
        ((LieSubalgebra.toSubmodule_le_toSubmodule _ _).2
          (lieSubalgebraOfSubgroup_mono (I := I) hle)) :=
  lieWeightOfSubgroup_comp hK' hK _ _ (fun _ ↦ Subtype.ext rfl) χ

end Naturality

end TauCeti.Lie
