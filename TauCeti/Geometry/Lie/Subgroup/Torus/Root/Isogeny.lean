/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RankOne
public import TauCeti.Geometry.Lie.Subgroup.Comap
public import TauCeti.Geometry.Lie.Subgroup.Torus.Root.Character

/-!
# Root data along a homomorphism with bijective differential

Let `f : G → G'` be a smooth homomorphism of Lie groups whose Lie map `df : 𝔤 → 𝔤'` is bijective,
for instance the quotient map of a compact Lie group by a finite central subgroup, such as
`SU(2) → SO(3)`. Let `T' ≤ G'` be a closed subgroup, for instance a maximal torus, and
`T = f⁻¹(T')` its preimage. For a central quotient of a compact connected group and a maximal
torus `T'`, the preimage is the maximal torus of `G` over `T'`, since the center of a compact
connected group lies in each of its maximal tori. The Lie algebra of `T` is `df⁻¹(𝔱')`
(`TauCeti.Lie.lieSubalgebraOfSubgroup_comap`), so `df` restricts to a linear isomorphism
`e : 𝔱 ≃ 𝔱'` (`TauCeti.Lie.lieSubalgebraOfSubgroupComapEquiv`). Let `B` and `B'` be forms on `𝔤`
and `𝔤'` with `B'(df X, df Y) = B(X, Y)`. This file shows that `f` carries the root data of `T`
attached to `B` to the corresponding data of `T'`:

* **root planes**: a root plane `V` of `𝔱` with root `α` and rotation `J` gives the root plane
  `df V` of `𝔱'` with root `α ∘ e⁻¹` and rotation `df ∘ J ∘ df⁻¹`
  (`TauCeti.IsRootPlane.map_lieMap`);
* **root characters**: the root character `χ'` of `df V` satisfies `χ'(f x) = χ(x)` for the root
  character `χ` of `V` (`TauCeti.IsRootPlane.rootCharacter_map_lieMap_apply`);
* **coroots**: `c ∈ 𝔱` satisfies `α(c) = 2` and is `B`-orthogonal to `ker α` exactly when
  `e c ∈ 𝔱'` has these properties for `α ∘ e⁻¹` and `B'` (`TauCeti.Lie.coroot_lieMap_iff`);
* **integral functionals**: `exp(e X) = f(exp X)`
  (`TauCeti.Lie.lieExp_lieSubalgebraOfSubgroupComapEquiv`), so `e` carries the period lattice
  `(2π)⁻¹ ker(exp)` of `T` into that of `T'`, and a functional `ℓ` on `𝔱'` taking values in `2πℤ`
  on the kernel of the exponential of `T'` gives the functional `ℓ ∘ e` with the same property on
  `T` (`TauCeti.Lie.exists_apply_eq_intCast_mul_lieSubalgebraOfSubgroupComapEquiv`);
* **rank-one homomorphisms**: if `φ : SU(2) → G` is a rank-one homomorphism of the root `α` with
  root vectors `u, w` (`TauCeti.IsRankOneMorphism`), then the composite `f ∘ φ` is a rank-one
  homomorphism of the root `α ∘ e⁻¹` with root vectors `df u, df w`
  (`TauCeti.IsRankOneMorphism.comp`). Its differential is `df ∘ dφ` (`lieMap_comp`), so it sends
  `diag(i, -i)` to the image `e α∨` of the coroot.

The converse of the integrality statement fails, and the composite rank-one homomorphism may acquire
a kernel. Take `f : SU(2) → SO(3)`, the diagonal torus `T` of `SU(2)` with Lie algebra `ℝ H`,
`H = diag(i, -i)`, and its root `α` with `α(H) = 2`. Since `exp(t H) = 1` exactly for `t ∈ 2πℤ`,
the functional `α / 2` takes values in `2πℤ` on the kernel of the exponential of `T`. But
`exp(π H) = -1`, so the exponential of `e(π H)` is `f(-1) = 1`, while `(α / 2) ∘ e⁻¹` takes the
value `π` there. The rank-one
homomorphism `id : SU(2) → SU(2)` is injective, while its composite with `f` has kernel `{±1}`;
every rank-one homomorphism has kernel in `{±1}`
(`ContMDiffMonoidMorphism.ker_le_center_of_lieMap_ne_zero`).

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter V, §§ 1–2 and § 7.
* B. Conrad and C. Landesman, *Compact Lie Groups*, Appendices Q and R (central isogenies, roots,
  coroots and their integrality).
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
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
  [FiniteDimensional ℝ E'] [LieGroup I' ∞ G'] [T2Space G']
  {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)}
  {B' : LinearMap.BilinForm ℝ (LeftInvariantDerivation I' G')}
  {f : ContMDiffMonoidMorphism I I' ∞ G G'} {T' : Subgroup G'}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Lie

/-- The isomorphism `e : 𝔱 ≃ 𝔱'` induced by `f` intertwines the exponentials of `T = f⁻¹(T')`
and `T'` through `f`: `exp(e X) = f(exp X)`. -/
theorem lieExp_lieSubalgebraOfSubgroupComapEquiv (hf : Function.Bijective (lieMap f))
    (hT' : IsClosed (T' : Set G'))
    (X : (lieSubalgebraOfSubgroup (I := I) (T'.comap f.toMonoidHom)).toSubmodule) :
    lieExp (I := I')
        (lieSubalgebraOfSubgroupComapEquiv f hf hT' X : LeftInvariantDerivation I' G') =
      f (lieExp (I := I) (X : LeftInvariantDerivation I G)) := by
  rw [coe_lieSubalgebraOfSubgroupComapEquiv_apply, map_lieExp]

/-- **Coroots along a homomorphism with bijective differential.** Let `B'(df X, df Y) = B(X, Y)`,
let `α` be a functional on the Lie algebra `𝔱` of `f⁻¹(T')`, and let `e : 𝔱 ≃ 𝔱'` be the
restriction of `df`. Then `e c` satisfies the coroot conditions for `α ∘ e⁻¹` and `B'`, value `2`
and orthogonality to the kernel, exactly when `c` satisfies them for `α` and `B`. -/
theorem coroot_lieMap_iff (hf : Function.Bijective (lieMap f)) (hT' : IsClosed (T' : Set G'))
    (hB : ∀ X Y, B' (lieMap f X) (lieMap f Y) = B X Y)
    (α : Dual ℝ (lieSubalgebraOfSubgroup (I := I) (T'.comap f.toMonoidHom)).toSubmodule)
    (c : (lieSubalgebraOfSubgroup (I := I) (T'.comap f.toMonoidHom)).toSubmodule) :
    ((α ∘ₗ (lieSubalgebraOfSubgroupComapEquiv f hf hT').symm.toLinearMap)
          (lieSubalgebraOfSubgroupComapEquiv f hf hT' c) = 2 ∧
        ∀ X : (lieSubalgebraOfSubgroup (I := I') T').toSubmodule,
          (α ∘ₗ (lieSubalgebraOfSubgroupComapEquiv f hf hT').symm.toLinearMap) X = 0 →
            B' (X : LeftInvariantDerivation I' G') (lieSubalgebraOfSubgroupComapEquiv f hf hT' c) =
              0) ↔
      α c = 2 ∧ ∀ X : (lieSubalgebraOfSubgroup (I := I) (T'.comap f.toMonoidHom)).toSubmodule,
        α X = 0 → B (X : LeftInvariantDerivation I G) c = 0 := by
  set e := lieSubalgebraOfSubgroupComapEquiv f hf hT'
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  refine and_congr_right fun _ ↦ ⟨fun hc X hX ↦ ?_, fun hc X hX ↦ ?_⟩
  · have hX' := hc (e X) (by rwa [LinearEquiv.symm_apply_apply])
    rwa [coe_lieSubalgebraOfSubgroupComapEquiv_apply, coe_lieSubalgebraOfSubgroupComapEquiv_apply,
      hB] at hX'
  · obtain ⟨X, rfl⟩ := e.surjective X
    rw [LinearEquiv.symm_apply_apply] at hX
    rw [coe_lieSubalgebraOfSubgroupComapEquiv_apply, coe_lieSubalgebraOfSubgroupComapEquiv_apply,
      hB]
    exact hc X hX

/-- **Integral functionals pull back along a homomorphism with bijective differential.** If a
functional `ℓ` on the Lie algebra of `T'` takes values in `2πℤ` on the kernel of the exponential,
then so does `ℓ ∘ e` on the Lie algebra of `f⁻¹(T')`, where `e` is the restriction of `df`: the
exponential of `e X` is `f(exp X)`, which is `1` when `exp X = 1`. -/
theorem exists_apply_eq_intCast_mul_lieSubalgebraOfSubgroupComapEquiv
    (hf : Function.Bijective (lieMap f)) (hT' : IsClosed (T' : Set G'))
    {ℓ : Dual ℝ (lieSubalgebraOfSubgroup (I := I') T').toSubmodule}
    (hℓ : ∀ Y : (lieSubalgebraOfSubgroup (I := I') T').toSubmodule,
      lieExp (I := I') (Y : LeftInvariantDerivation I' G') = 1 → ∃ n : ℤ, ℓ Y = n * (2 * π))
    (X : (lieSubalgebraOfSubgroup (I := I) (T'.comap f.toMonoidHom)).toSubmodule)
    (hX : lieExp (I := I) (X : LeftInvariantDerivation I G) = 1) :
    ∃ n : ℤ, ℓ (lieSubalgebraOfSubgroupComapEquiv f hf hT' X) = n * (2 * π) :=
  hℓ _ (by rw [lieExp_lieSubalgebraOfSubgroupComapEquiv, hX, map_one])

end TauCeti.Lie

namespace TauCeti.IsRootPlane

open Lie

variable {α : Dual ℝ (lieSubalgebraOfSubgroup (I := I) (T'.comap f.toMonoidHom)).toSubmodule}
  {V : Submodule ℝ (LeftInvariantDerivation I G)} {J : Module.End ℝ V}

/-- **Root planes along a homomorphism with bijective differential.** Let
`B'(df X, df Y) = B(X, Y)`. If `V` is a root plane of the Lie algebra `𝔱` of `f⁻¹(T')` with root
`α` and rotation `J`, then `df V` is a root plane of the Lie algebra `𝔱'` of `T'`, with root
`α ∘ e⁻¹` for the restriction `e : 𝔱 ≃ 𝔱'` of `df`, and rotation `df ∘ J ∘ df⁻¹`. -/
theorem map_lieMap (hf : Function.Bijective (lieMap f)) (hT' : IsClosed (T' : Set G'))
    (h : IsRootPlane B (lieSubalgebraOfSubgroup (I := I) (T'.comap f.toMonoidHom)).toSubmodule
      α V J)
    (hB : ∀ X Y, B' (lieMap f X) (lieMap f Y) = B X Y) :
    IsRootPlane B' (lieSubalgebraOfSubgroup (I := I') T').toSubmodule
      (α ∘ₗ (lieSubalgebraOfSubgroupComapEquiv f hf hT').symm.toLinearMap)
      (V.map ((LieEquiv.ofBijective (lieMap f) hf).toLinearEquiv :
        LeftInvariantDerivation I G →ₗ[ℝ] LeftInvariantDerivation I' G'))
      (((LieEquiv.ofBijective (lieMap f) hf).toLinearEquiv.submoduleMap V).conj J) :=
  h.map (LieEquiv.ofBijective (lieMap f) hf) hB _
    (coe_lieSubalgebraOfSubgroupComapEquiv_apply f hf hT') _ (LinearEquiv.submoduleMap_apply _ V)

variable [IsMulCommutative T'] [IsMulCommutative (T'.comap f.toMonoidHom)]

/-- **Root characters along a homomorphism with bijective differential.** Let `T'` be a closed
connected commutative subgroup whose preimage `f⁻¹(T')` is connected and commutative too. The
root character `χ'` of the root plane `df V` of `T'` (`TauCeti.IsRootPlane.map_lieMap`) takes the
value `χ(x)` at `f(x)`, where `χ` is the root character of `V`: `χ = χ' ∘ f` on `f⁻¹(T')`. -/
theorem rootCharacter_map_lieMap_apply (hf : Function.Bijective (lieMap f))
    (hT' : IsClosed (T' : Set G')) (hconn' : IsPreconnected (T' : Set G'))
    (h : IsRootPlane B (lieSubalgebraOfSubgroup (I := I) (T'.comap f.toMonoidHom)).toSubmodule
      α V J)
    (hB : ∀ X Y, B' (lieMap f X) (lieMap f Y) = B X Y)
    (hconn : IsPreconnected ((T'.comap f.toMonoidHom : Subgroup G) : Set G)) (hV : V ≠ ⊥)
    (x : T'.comap f.toMonoidHom) :
    (h.map_lieMap hf hT' hB).rootCharacter hT' hconn'
        (mt Submodule.map_eq_bot_iff.1 hV) ⟨f x, x.property⟩ =
      h.rootCharacter (hT'.preimage f.contMDiff_toFun.continuous) hconn hV x := by
  have hT := hT'.preimage f.contMDiff_toFun.continuous
  -- Both sides are determined by their values on exponentials.
  have key := (h.eq_rootCharacter_iff hT hconn hV
    (ψ := fun x ↦ (h.map_lieMap hf hT' hB).rootCharacter hT' hconn'
      (mt Submodule.map_eq_bot_iff.1 hV) ⟨f x, x.property⟩)).2 fun X ↦ by
    rw [(h.map_lieMap hf hT' hB).rootCharacter_apply_of_lieExp_eq hT' hconn'
      (mt Submodule.map_eq_bot_iff.1 hV) _ (lieSubalgebraOfSubgroupComapEquiv f hf hT' X),
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [lieExp_lieSubalgebraOfSubgroupComapEquiv]
  exact congrFun key x

end TauCeti.IsRootPlane

end General

/-! ### Rank-one homomorphisms -/

section RankOne

namespace TauCeti.IsRankOneMorphism

open Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
  [T2Space G']
  {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)}
  {B' : LinearMap.BilinForm ℝ (LeftInvariantDerivation I' G')}
  {f : ContMDiffMonoidMorphism I I' ∞ G G'} {T' : Subgroup G'}
  {α : Dual ℝ (lieSubalgebraOfSubgroup (I := I) (T'.comap f.toMonoidHom)).toSubmodule}
  {u w : LeftInvariantDerivation I G}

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

/-- **Rank-one homomorphisms along a homomorphism with bijective differential.** Let
`B'(df X, df Y) = B(X, Y)`, and let `φ : SU(2) → G` be a rank-one homomorphism of the root `α` of
the Lie algebra `𝔱` of `f⁻¹(T')` with root vectors `u, w`. Then the composite `f ∘ φ` is a rank-one
homomorphism of the root `α ∘ e⁻¹` of the Lie algebra of `T'` with root vectors `df u, df w`, where
`e : 𝔱 ≃ 𝔱'` is the restriction of `df`. -/
theorem comp (hf : Function.Bijective (lieMap f)) (hT' : IsClosed (T' : Set G'))
    (hφ : IsRankOneMorphism B
      (lieSubalgebraOfSubgroup (I := I) (T'.comap f.toMonoidHom)).toSubmodule α u w φ)
    (hB : ∀ X Y, B' (lieMap f X) (lieMap f Y) = B X Y) :
    IsRankOneMorphism B' (lieSubalgebraOfSubgroup (I := I') T').toSubmodule
      (α ∘ₗ (lieSubalgebraOfSubgroupComapEquiv f hf hT').symm.toLinearMap) (lieMap f u)
      (lieMap f w) (f.comp φ) := by
  set e := lieSubalgebraOfSubgroupComapEquiv f hf hT'
  -- The differential of the composite is `df ∘ dφ`.
  have hL (X) : lieMap (f.comp φ) X = lieMap f (lieMap φ X) := by
    rw [lieMap_comp, LieHom.comp_apply]
  have hψt : lieMap (f.comp φ) SU2.torusGenerator = e ⟨_, hφ.torusGenerator_mem⟩ := by
    rw [hL, coe_lieSubalgebraOfSubgroupComapEquiv_apply]
  have hmem := hψt ▸ (e ⟨_, hφ.torusGenerator_mem⟩).property
  have hc : (⟨_, hmem⟩ : (lieSubalgebraOfSubgroup (I := I') T').toSubmodule) =
      e ⟨_, hφ.torusGenerator_mem⟩ :=
    Subtype.ext hψt
  obtain ⟨h₂, hB'⟩ := (coroot_lieMap_iff hf hT' hB α ⟨_, hφ.torusGenerator_mem⟩).2
    ⟨hφ.apply_torusGenerator, hφ.orthogonal_torusGenerator⟩
  obtain ⟨c, hc₀, h₀, h₁⟩ := hφ.exists_pos_smul
  refine ⟨fun X Y hXY ↦ hφ.injective_lieMap (hf.1 (by simpa only [hL] using hXY)),
    hmem, hc ▸ h₂, fun H hH ↦ hψt ▸ hB' H hH, c, hc₀, ?_, ?_⟩
  · rw [hL, h₀, map_smul]
  · rw [hL, h₁, map_smul]

end TauCeti.IsRankOneMorphism

end RankOne
