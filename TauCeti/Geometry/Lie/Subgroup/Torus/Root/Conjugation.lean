/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RankOne
public import TauCeti.Geometry.Lie.Subgroup.Torus.Root.Character
public import TauCeti.Topology.Algebra.Group.Conjugacy
import TauCeti.Geometry.Lie.Adjoint.LieMap

/-!
# Root data under conjugation of a torus

Let `T` be a subgroup of a Lie group `G`, for instance a maximal torus, with Lie algebra
`𝔱 ⊆ 𝔤`, and let `g ∈ G`. The Lie algebra of the conjugate `T' = g T g⁻¹` is `Ad g 𝔱`
(`TauCeti.Lie.lieSubalgebraOfSubgroup_map_conj`), through the linear isomorphism
`e = Ad g : 𝔱 ≃ 𝔱'` (`TauCeti.Lie.lieSubalgebraOfSubgroupMapConjEquiv`). This file shows that
conjugation by `g` carries all the root data of `T` attached to an `Ad g`-invariant form `B` on `𝔤`
to the corresponding data of `T'`:

* **root planes**: a root plane `V` of `𝔱` with root `α` and rotation `J` gives the root plane
  `Ad g V` of `𝔱'` with root `α ∘ e⁻¹` and rotation `Ad g ∘ J ∘ Ad g⁻¹`
  (`TauCeti.IsRootPlane.map_conj`);
* **root characters**: the root character of the conjugate plane is the root character of `V`
  composed with the inverse conjugation, `χ'(g x g⁻¹) = χ(x)`
  (`TauCeti.IsRootPlane.rootCharacter_map_conj_apply`);
* **coroots**: `c ∈ 𝔱` satisfies `α(c) = 2` and is `B`-orthogonal to `ker α` exactly when
  `e c ∈ 𝔱'` has these properties for `α ∘ e⁻¹` (`TauCeti.Lie.coroot_map_conj_iff`);
* **period lattices and integral functionals**: `exp(e X) = 1` exactly when `exp X = 1`
  (`TauCeti.Lie.lieExp_lieSubalgebraOfSubgroupMapConjEquiv_eq_one_iff`), so `e` carries the period
  lattice `(2π)⁻¹ ker(exp)` of `T` onto that of `T'`, and
  `ℓ ∈ 𝔱*` takes values in `2πℤ` on the kernel of the exponential exactly when `ℓ ∘ e⁻¹` does
  (`TauCeti.Lie.exists_apply_eq_intCast_mul_map_conj_iff`);
* **rank-one homomorphisms**: if `φ : SU(2) → G` is a rank-one homomorphism of the root `α` with
  root vectors `u, w` (`TauCeti.IsRankOneMorphism`), then its conjugate `x ↦ g φ(x) g⁻¹` is a
  rank-one homomorphism of the root `α ∘ e⁻¹` with root vectors `Ad g u, Ad g w`
  (`TauCeti.IsRankOneMorphism.map_conj`). Its differential is `Ad g ∘ dφ`
  (`ContMDiffMonoidMorphism.lieMap_conj`), so it sends `diag(i, -i)` to the conjugate coroot.

An invariant form obtained by averaging over a compact group, as in
`TauCeti.Lie.exists_isSymm_bilinForm_Ad_invariant`, is `Ad g`-invariant for every `g`. Nothing here
uses compactness, maximality or connectedness of `T` beyond what the root character itself needs.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter IV, § 1 and Chapter V, §§ 1–2.
* B. Conrad and C. Landesman, *Compact Lie Groups*, Appendix R (roots, coroots and their
  integrality).
-/

public section

noncomputable section

open Module (Dual)
open Real
open scoped ContDiff Manifold

/-! ### Root planes, root characters, coroots and integrality -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]
  {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)} {T : Subgroup G} {g : G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.IsRootPlane

open Lie

variable {α : Dual ℝ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule}
  {V : Submodule ℝ (LeftInvariantDerivation I G)} {J : Module.End ℝ V}

/-- **Root planes of a conjugate subgroup.** Let `B` be invariant under `Ad g`. If `V` is a root
plane of the Lie algebra `𝔱` of `T` with root `α` and rotation `J`, then `Ad g V` is a root plane of
the Lie algebra `Ad g 𝔱` of `g T g⁻¹`, with root `α ∘ Ad g⁻¹` and rotation `Ad g ∘ J ∘ Ad g⁻¹`. -/
theorem map_conj (h : IsRootPlane B (lieSubalgebraOfSubgroup (I := I) T).toSubmodule α V J)
    (hB : ∀ X Y, B (Ad (I := I) g X) (Ad (I := I) g Y) = B X Y) :
    IsRootPlane B
      (lieSubalgebraOfSubgroup (I := I) (T.map (MulAut.conj g).toMonoidHom)).toSubmodule
      (α ∘ₗ (lieSubalgebraOfSubgroupMapConjEquiv T g).symm.toLinearMap)
      (V.map ((Ad (I := I) g).toLinearEquiv : LeftInvariantDerivation I G →ₗ[ℝ] _))
      (((Ad (I := I) g).toLinearEquiv.submoduleMap V).conj J) :=
  h.map (Ad (I := I) g) hB _ (coe_lieSubalgebraOfSubgroupMapConjEquiv_apply T g) _
    (LinearEquiv.submoduleMap_apply _ V)

variable [IsMulCommutative T]
  (h : IsRootPlane B (lieSubalgebraOfSubgroup (I := I) T).toSubmodule α V J)
  (hB : ∀ X Y, B (Ad (I := I) g X) (Ad (I := I) g Y) = B X Y)
  (hT : IsClosed (T : Set G)) (hconn : IsPreconnected (T : Set G)) (hV : V ≠ ⊥)

/-- **Root characters of a conjugate torus.** The root character of the conjugate root plane
`Ad g V` of `g T g⁻¹` takes the value `χ(x)` at `g x g⁻¹`, where `χ` is the root character of `V`:
conjugation by `g` carries `χ` to the root character of `Ad g V`. -/
theorem rootCharacter_map_conj_apply (x : T) :
    haveI := topologicalGroup_of_lieGroup I ∞ (G := G)
    (h.map_conj hB).rootCharacter (Subgroup.isClosed_map_conj hT g)
        (Subgroup.isPreconnected_map_conj hconn g) (mt Submodule.map_eq_bot_iff.1 hV)
        ⟨g * x * g⁻¹, Subgroup.mem_map.2 ⟨x, x.property, rfl⟩⟩ =
      h.rootCharacter hT hconn hV x := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have hT' := Subgroup.isClosed_map_conj hT g
  have hconn' := Subgroup.isPreconnected_map_conj hconn g
  have hV' := mt (Submodule.map_eq_bot_iff (e := (Ad (I := I) g).toLinearEquiv)).1 hV
  -- Both sides are determined by their values on exponentials.
  have key := (h.eq_rootCharacter_iff hT hconn hV
    (ψ := fun x ↦ (h.map_conj hB).rootCharacter hT' hconn' hV'
      ⟨g * x * g⁻¹, Subgroup.mem_map.2 ⟨x, x.property, rfl⟩⟩)).2 fun X ↦ by
    rw [(h.map_conj hB).rootCharacter_apply_of_lieExp_eq hT' hconn' hV' _
      (lieSubalgebraOfSubgroupMapConjEquiv T g X), LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    rw [coe_lieSubalgebraOfSubgroupMapConjEquiv_apply, ← conj_lieExp]
  exact congrFun key x

end TauCeti.IsRootPlane

namespace TauCeti.Lie

/-- **Torus conjugation transports coroots.** Let `B` be invariant under `Ad g`, let `α` be a
functional on the Lie algebra `𝔱` of `T`, and let `e = Ad g : 𝔱 ≃ Ad g 𝔱` be the isomorphism onto
the Lie algebra of `g T g⁻¹`. Then `e c` satisfies the coroot conditions for `α ∘ e⁻¹`, value `2`
and `B`-orthogonality to the kernel, exactly when `c` satisfies them for `α`. -/
theorem coroot_map_conj_iff (hB : ∀ X Y, B (Ad (I := I) g X) (Ad (I := I) g Y) = B X Y)
    (α : Dual ℝ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    (c : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
    ((α ∘ₗ (lieSubalgebraOfSubgroupMapConjEquiv T g).symm.toLinearMap)
          (lieSubalgebraOfSubgroupMapConjEquiv T g c) = 2 ∧
        ∀ X : (lieSubalgebraOfSubgroup (I := I) (T.map (MulAut.conj g).toMonoidHom)).toSubmodule,
          (α ∘ₗ (lieSubalgebraOfSubgroupMapConjEquiv T g).symm.toLinearMap) X = 0 →
            B (X : LeftInvariantDerivation I G) (lieSubalgebraOfSubgroupMapConjEquiv T g c) = 0) ↔
      α c = 2 ∧ ∀ X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule,
        α X = 0 → B (X : LeftInvariantDerivation I G) c = 0 := by
  set e := lieSubalgebraOfSubgroupMapConjEquiv (I := I) T g
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  refine and_congr_right fun _ ↦ ⟨fun hc X hX ↦ ?_, fun hc X hX ↦ ?_⟩
  · have hX' := hc (e X) (by rwa [LinearEquiv.symm_apply_apply])
    rwa [coe_lieSubalgebraOfSubgroupMapConjEquiv_apply,
      coe_lieSubalgebraOfSubgroupMapConjEquiv_apply, hB] at hX'
  · obtain ⟨X, rfl⟩ := e.surjective X
    rw [LinearEquiv.symm_apply_apply] at hX
    rw [coe_lieSubalgebraOfSubgroupMapConjEquiv_apply,
      coe_lieSubalgebraOfSubgroupMapConjEquiv_apply, hB]
    exact hc X hX

/-- **Torus conjugation transports integral functionals.** A functional `ℓ` on the Lie algebra of
`T` takes values in `2πℤ` on the kernel of the exponential exactly when `ℓ ∘ Ad g⁻¹` does on the
Lie algebra of `g T g⁻¹`. -/
theorem exists_apply_eq_intCast_mul_map_conj_iff
    (ℓ : Dual ℝ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
    (∀ X : (lieSubalgebraOfSubgroup (I := I) (T.map (MulAut.conj g).toMonoidHom)).toSubmodule,
        lieExp (I := I) (X : LeftInvariantDerivation I G) = 1 →
          ∃ n : ℤ, ℓ ((lieSubalgebraOfSubgroupMapConjEquiv T g).symm X) = n * (2 * π)) ↔
      ∀ X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule,
        lieExp (I := I) (X : LeftInvariantDerivation I G) = 1 → ∃ n : ℤ, ℓ X = n * (2 * π) := by
  set e := lieSubalgebraOfSubgroupMapConjEquiv (I := I) T g
  refine ⟨fun hℓ X hX ↦ ?_, fun hℓ X hX ↦ ?_⟩
  · simpa only [LinearEquiv.symm_apply_apply] using
      hℓ (e X) ((lieExp_lieSubalgebraOfSubgroupMapConjEquiv_eq_one_iff X).2 hX)
  · obtain ⟨X, rfl⟩ := e.surjective X
    rw [LinearEquiv.symm_apply_apply]
    exact hℓ X ((lieExp_lieSubalgebraOfSubgroupMapConjEquiv_eq_one_iff X).1 hX)

end TauCeti.Lie

end General

/-! ### Rank-one homomorphisms -/

section RankOne

namespace TauCeti.IsRankOneMorphism

open Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)} {T : Subgroup G} {g : G}
  {α : Dual ℝ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule} {u w : LeftInvariantDerivation I G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

-- Use the operator-norm topology under which `GL(2, ℂ)` is a Lie group, as in
-- `TauCeti.RepresentationTheory.SU2.LieGroup`.
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
  TauCeti.normedAlgebraRatOfReal

open scoped Matrix.Norms.Operator

variable {φ : ContMDiffMonoidMorphism 𝓘(ℝ, SU2.lieAlgebra.toSubmodule) I ∞
  (GLSpecialUnitary (Fin 2) ℂ) G}

/-- **Torus conjugation transports rank-one homomorphisms.** Let `B` be invariant under `Ad g`,
and let `φ : SU(2) → G` be a rank-one homomorphism of the root `α` of the Lie algebra `𝔱` of `T`
with root vectors `u, w`. Then its conjugate `x ↦ g φ(x) g⁻¹` is a rank-one homomorphism of the
root `α ∘ Ad g⁻¹` of the Lie algebra of `g T g⁻¹` with root vectors `Ad g u, Ad g w`. -/
theorem map_conj (hφ : IsRankOneMorphism B (lieSubalgebraOfSubgroup (I := I) T).toSubmodule α u w φ)
    (hB : ∀ X Y, B (Ad (I := I) g X) (Ad (I := I) g Y) = B X Y) :
    IsRankOneMorphism B
      (lieSubalgebraOfSubgroup (I := I) (T.map (MulAut.conj g).toMonoidHom)).toSubmodule
      (α ∘ₗ (lieSubalgebraOfSubgroupMapConjEquiv T g).symm.toLinearMap) (Ad (I := I) g u)
      (Ad (I := I) g w) (φ.conj g) := by
  set e := lieSubalgebraOfSubgroupMapConjEquiv (I := I) T g
  -- The differential of the conjugate is `Ad g ∘ dφ`.
  have hL (X) : lieMap (φ.conj g) X = Ad (I := I) g (lieMap φ X) := by
    rw [φ.lieMap_conj, LieHom.comp_apply, LieEquiv.coe_toLieHom]
  have hψt : lieMap (φ.conj g) SU2.torusGenerator = e ⟨_, hφ.torusGenerator_mem⟩ := by
    rw [hL, coe_lieSubalgebraOfSubgroupMapConjEquiv_apply]
  have hmem := hψt ▸ (e ⟨_, hφ.torusGenerator_mem⟩).property
  have hc : (⟨_, hmem⟩ : (lieSubalgebraOfSubgroup (I := I)
      (T.map (MulAut.conj g).toMonoidHom)).toSubmodule) = e ⟨_, hφ.torusGenerator_mem⟩ :=
    Subtype.ext hψt
  obtain ⟨h₂, hB'⟩ := (coroot_map_conj_iff hB α ⟨_, hφ.torusGenerator_mem⟩).2
    ⟨hφ.apply_torusGenerator, hφ.orthogonal_torusGenerator⟩
  obtain ⟨c, hc₀, h₀, h₁⟩ := hφ.exists_pos_smul
  refine ⟨fun X Y hXY ↦ hφ.injective_lieMap
      (EquivLike.injective (Ad (I := I) g) (by simpa only [hL] using hXY)),
    hmem, hc ▸ h₂, fun H hH ↦ hψt ▸ hB' H hH, c, hc₀, ?_, ?_⟩
  · rw [hL, h₀, map_smul]
  · rw [hL, h₁, map_smul]

end TauCeti.IsRankOneMorphism

end RankOne
