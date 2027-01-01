/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.Iwasawa.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.GroupTheory.Nilpotent
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Exponential.Product.Chart
import TauCeti.Geometry.Lie.Exponential.Smoothness
import TauCeti.Geometry.Lie.Iwasawa.Logarithm
import TauCeti.Geometry.Lie.RealReductive.Iwasawa.Model
import TauCeti.Geometry.Lie.RealReductive.Polar
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Nilpotent

/-!
# The Iwasawa decomposition of a real reductive group

Let `(K, A, N)` be an Iwasawa triple of a real Lie group `G`: `K` is the fixed subgroup of a Cartan
involution, `A = exp 𝔞` for a maximal abelian subspace `𝔞` of `𝔭`, and `N` is any closed connected
subgroup which is the exponential of its Lie algebra `𝔫`, with `[𝔞, 𝔫] ⊆ 𝔫` and
`𝔤 = (𝔨 + 𝔞) ⊕ 𝔫`. This file proves the **Iwasawa decomposition** `G = K A N`: multiplication
`K × A × N → G` is

* a bijection (`TauCeti.Lie.iwasawaDecomposition`);
* a homeomorphism (`TauCeti.Lie.IwasawaData.iwasawaHomeomorph`);
* a diffeomorphism (`TauCeti.Lie.IwasawaData.iwasawaDiffeomorph`), for all smooth structures on
  `K`, `A`, `N` for which the inclusions into `G` are smooth embeddings, such as those of the
  closed-subgroup theorem (`TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`): `K` is compact, `A`
  is closed (`TauCeti.Lie.IwasawaData.isClosed_A`), and `N` is closed by definition.

The factors `k`, `a` and `n` of `g` are smooth functions of `g`
(`TauCeti.Lie.IsIwasawaTriple.exists_contMDiff_factors`).

Moreover `N` is a nilpotent group (`TauCeti.Lie.IwasawaData.isNilpotent_N`), and `A N` is a closed
subgroup meeting `K` trivially.

## Proof

In a matrix model of `G` in which `K` is orthogonal, `𝔞` diagonal and `𝔫` strictly upper triangular
(`TauCeti.Lie.CartanInvolution.exists_triangular_model`), the logarithms of the factors `exp X` and
`exp Y` of `g = k exp X exp Y` are linear functions of those of the Gram–Schmidt factors of the
matrix of `g`. So `X` and `Y` extend to smooth functions on `G`
(`TauCeti.Lie.IwasawaData.exists_contMDiff_coordinates`). This gives uniqueness, the smoothness of
the inverse, and that `A N` and `K A N` are closed. The product `exp 𝔨 exp (𝔞 + 𝔫)` is a
neighbourhood of `1`, so `K A N` is also open; it contains `K`, which meets every component of `G`
by the Cartan decomposition.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
-/

public noncomputable section

open Manifold Matrix.GeneralLinearGroup Topology
open scoped ContDiff Manifold Pointwise

attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

namespace IwasawaData

variable (D : IwasawaData I G)

/-! ### Uniqueness and smooth coordinates -/

/-- The triangular matrix model of Iwasawa data. -/
private theorem exists_triangular_model :
    ∃ (n : ℕ) (φ : G →ₜ* GL (Fin n) ℝ)
      (f : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ),
      Finite (φ : G →* GL (Fin n) ℝ).ker ∧ Function.Injective f ∧
      (∀ X, NormedSpace.exp (f X) = (φ (lieExp X) : Matrix (Fin n) (Fin n) ℝ)) ∧
      (∀ k ∈ D.K, φ k ∈ unitarySubgroup (GL (Fin n) ℝ)) ∧
      (∀ X ∈ D.𝔞, (f X).IsDiag) ∧
      (∀ Y ∈ D.𝔫, (f Y).StrictBlockTriangular id) :=
  D.cartan.exists_triangular_model D.isMaximalAbelianInP.le_cartanP
    (fun _ hX _ hY ↦ D.lie_eq_zero hX hY) D.lie_mem_of_mem D.disjoint_restrictedRootSpace_zero_𝔫

/-- **Smooth Iwasawa coordinates.** There are smooth functions on `G`, with values in `𝔞` and `𝔫`,
whose values at `k * exp X * exp Y`, for `k ∈ K`, `X ∈ 𝔞` and `Y ∈ 𝔫`, are `X` and `Y`. -/
theorem exists_contMDiff_coordinates :
    ∃ (a : G → D.𝔞) (u : G → D.𝔫.toSubmodule),
      ContMDiff I 𝓘(ℝ, D.𝔞) ∞ a ∧ ContMDiff I 𝓘(ℝ, D.𝔫.toSubmodule) ∞ u ∧
      ∀ k ∈ D.K, ∀ (X : D.𝔞) (Y : D.𝔫.toSubmodule),
        a (k * lieExp (X : LeftInvariantDerivation I G) *
          lieExp (Y : LeftInvariantDerivation I G)) = X ∧
        u (k * lieExp (X : LeftInvariantDerivation I G) *
          lieExp (Y : LeftInvariantDerivation I G)) = Y := by
  obtain ⟨n, φ, f, -, hf, hexp, hK, h𝔞, h𝔫⟩ := D.exists_triangular_model
  have hinj (S : Submodule ℝ (LeftInvariantDerivation I G)) :
      LinearMap.ker ((f : LeftInvariantDerivation I G →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) ∘ₗ
        S.subtype) = ⊥ :=
    LinearMap.ker_eq_bot.2 (hf.comp Subtype.val_injective)
  obtain ⟨La, hLa⟩ := LinearMap.exists_leftInverse_of_injective _ (hinj D.𝔞)
  obtain ⟨Ln, hLn⟩ := LinearMap.exists_leftInverse_of_injective _ (hinj D.𝔫.toSubmodule)
  have hφ : Continuous (φ : G →* GL (Fin n) ℝ) := map_continuous φ
  refine ⟨fun g ↦ La (iwasawaDiagonalLog (φ g)), fun g ↦ Ln (iwasawaUnitriangularLog (φ g)),
    contMDiff_iwasawaDiagonalLog_comp hφ La, contMDiff_iwasawaUnitriangularLog_comp hφ Ln,
    fun k hk X Y ↦ ?_⟩
  have hg : (φ (k * lieExp (X : LeftInvariantDerivation I G) *
      lieExp (Y : LeftInvariantDerivation I G)) : Matrix (Fin n) (Fin n) ℝ) =
      φ k * NormedSpace.exp (f X) * NormedSpace.exp (f Y) := by
    rw [hexp, hexp, map_mul, map_mul, Units.val_mul, Units.val_mul]
  have hX := h𝔞 X X.property
  have hY := h𝔫 Y Y.property
  exact ⟨(congrArg La (iwasawaDiagonalLog_eq (hK k hk) hX hY hg)).trans (LinearMap.congr_fun hLa X),
    (congrArg Ln (iwasawaUnitriangularLog_eq (hK k hk) hX hY hg)).trans
      (LinearMap.congr_fun hLn Y)⟩

/-- **Uniqueness in the Iwasawa decomposition**, in exponential coordinates. -/
theorem injective_mul_lieExp_mul_lieExp :
    Function.Injective fun p : D.K × D.𝔞 × D.𝔫.toSubmodule ↦
      (p.1 : G) * lieExp (p.2.1 : LeftInvariantDerivation I G) *
        lieExp (p.2.2 : LeftInvariantDerivation I G) := by
  obtain ⟨a, u, -, -, h⟩ := D.exists_contMDiff_coordinates
  rintro ⟨k, X, Y⟩ ⟨k', X', Y'⟩ hp
  dsimp only at hp
  have hX : X = X' := by
    rw [← (h k k.property X Y).1, hp, (h k' k'.property X' Y').1]
  have hY : Y = Y' := by
    rw [← (h k k.property X Y).2, hp, (h k' k'.property X' Y').2]
  subst hX hY
  exact Prod.ext (Subtype.ext (mul_right_cancel (mul_right_cancel hp))) rfl

/-- **`N` is a nilpotent group.** -/
theorem isNilpotent_N : Group.IsNilpotent D.N := by
  obtain ⟨n, φ, f, -, hf, hexp, -, -, h𝔫⟩ := D.exists_triangular_model
  have hmem (g : D.N) : φ g ∈ upperUnitriangularGroup (Fin n) ℝ := by
    obtain ⟨Y, hY, hg⟩ := D.mem_N.1 g.property
    rw [UpperUnitriangularGroup.mem_iff, ← hg, ← hexp]
    exact (h𝔫 Y hY).isUpperUnitriangular_normedSpace_exp
  let ψ : D.N →* upperUnitriangularGroup (Fin n) ℝ :=
    ((φ : G →* GL (Fin n) ℝ).comp D.N.subtype).codRestrict _ hmem
  refine Subgroup.isNilpotent_of_ker_le_center ψ fun g hg ↦ ?_
  -- `φ` is injective on `N`, since `f` and the exponential of strictly triangular matrices are
  obtain ⟨Y, hY, hgY⟩ := D.mem_N.1 g.property
  have h1 : (φ g : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    congrArg (fun x : upperUnitriangularGroup (Fin n) ℝ ↦
      ((x : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) (MonoidHom.mem_ker.1 hg)
  rw [← hgY, ← hexp, ← NormedSpace.exp_zero (𝔸 := Matrix (Fin n) (Fin n) ℝ)] at h1
  have hY0 : f Y = 0 := by
    have h := congrArg (Matrix.triangularLog n) h1
    rwa [Matrix.triangularLog_exp (h𝔫 Y hY).blockTriangular fun _ ↦ rfl,
      Matrix.triangularLog_exp Matrix.BlockTriangular.zero fun _ ↦ rfl] at h
  have hY' : Y = 0 := hf (hY0.trans (map_zero f).symm)
  have hg1 : g = 1 := Subtype.ext (by rw [← hgY, hY', lieExp_zero, Subgroup.coe_one])
  exact hg1 ▸ one_mem _

/-! ### The subgroups `A` and `A N` -/

/-- **`A` is a closed subgroup.** -/
theorem isClosed_A : IsClosed (D.A : Set G) := by
  obtain ⟨a, _, ha, -, h⟩ := D.exists_contMDiff_coordinates
  have hset : (D.A : Set G) = {g | g = lieExp (a g : LeftInvariantDerivation I G)} := by
    ext g
    rw [SetLike.mem_coe, D.mem_A]
    constructor
    · rintro ⟨X, hX, rfl⟩
      have := (h 1 (one_mem _) ⟨X, hX⟩ 0).1
      rw [one_mul, Submodule.coe_zero, lieExp_zero, mul_one] at this
      rw [Set.mem_ofPred_eq, this]
    · exact fun hg ↦ ⟨a g, (a g).property, hg.symm⟩
  rw [hset]
  exact isClosed_eq continuous_id
    (contMDiff_lieExp.continuous.comp (continuous_subtypeVal.comp ha.continuous))

/-- `A` normalizes `N`. -/
theorem A_le_normalizer_N : D.A ≤ Subgroup.normalizer (D.N : Set G) := by
  have key : ∀ a ∈ D.A, ∀ g ∈ D.N, a * g * a⁻¹ ∈ D.N := by
    intro a ha g hg
    obtain ⟨X, hX, rfl⟩ := D.mem_A.1 ha
    obtain ⟨Y, hY, rfl⟩ := D.mem_N.1 hg
    rw [conj_lieExp]
    exact D.mem_N.2 ⟨_, Ad_lieExp_mem_of_forall_lie_mem (S := D.𝔫.toSubmodule)
      (D.lie_mem_of_mem X hX) hY, rfl⟩
  refine fun a ha ↦ Subgroup.mem_normalizer_iff.2 fun g ↦ ⟨key a ha g, fun hg ↦ ?_⟩
  simpa [mul_assoc] using key a⁻¹ (inv_mem ha) _ hg

/-- The elements of the subgroup `A N` generated by `A` and `N` are the products `a n`. -/
theorem mem_A_sup_N {g : G} :
    g ∈ D.A ⊔ D.N ↔ ∃ X ∈ D.𝔞, ∃ Y ∈ D.𝔫, lieExp X * lieExp Y = g := by
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ D.A_le_normalizer_N,
    Set.mem_mul]
  simp only [SetLike.mem_coe, mem_A, mem_N, exists_exists_and_eq_and]

/-- **`A N` is a closed subgroup.** -/
theorem isClosed_A_sup_N : IsClosed ((D.A ⊔ D.N : Subgroup G) : Set G) := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  obtain ⟨a, u, ha, hu, h⟩ := D.exists_contMDiff_coordinates
  have hset : ((D.A ⊔ D.N : Subgroup G) : Set G) =
      {g | g = lieExp (a g : LeftInvariantDerivation I G) *
        lieExp (u g : LeftInvariantDerivation I G)} := by
    ext g
    rw [SetLike.mem_coe, D.mem_A_sup_N]
    constructor
    · rintro ⟨X, hX, Y, hY, rfl⟩
      have := h 1 (one_mem _) ⟨X, hX⟩ ⟨Y, hY⟩
      rw [one_mul] at this
      rw [Set.mem_ofPred_eq, this.1, this.2]
    · exact fun hg ↦ ⟨a g, (a g).property, u g, (u g).property, hg.symm⟩
  rw [hset]
  exact isClosed_eq continuous_id
    ((contMDiff_lieExp.continuous.comp (continuous_subtypeVal.comp ha.continuous)).mul
      (contMDiff_lieExp.continuous.comp (continuous_subtypeVal.comp hu.continuous)))

/-- **`K ∩ A N = 1`.** -/
theorem disjoint_K_A_sup_N : Disjoint D.K (D.A ⊔ D.N) := by
  rw [Subgroup.disjoint_def]
  intro g hgK hg
  obtain ⟨X, hX, Y, hY, rfl⟩ := D.mem_A_sup_N.1 hg
  have := D.injective_mul_lieExp_mul_lieExp (a₁ := (⟨_, hgK⟩, 0, 0))
    (a₂ := (1, ⟨X, hX⟩, ⟨Y, hY⟩)) (by simp)
  exact congrArg (fun p ↦ (p.1 : G)) this

/-- **`K ∩ A = 1`.** -/
theorem disjoint_K_A : Disjoint D.K D.A := D.disjoint_K_A_sup_N.mono_right le_sup_left

/-! ### Existence -/

/-- `𝔤 = 𝔨 ⊕ (𝔞 + 𝔫)`. -/
theorem isCompl_lieSubalgebraOfSubgroup_K_𝔞_sup_𝔫 :
    IsCompl (lieSubalgebraOfSubgroup (I := I) D.K).toSubmodule (D.𝔞 ⊔ D.𝔫.toSubmodule) :=
  ⟨D.disjoint_lieSubalgebraOfSubgroup_K_𝔞.disjoint_sup_right_of_disjoint_sup_left
      D.isCompl_sup.disjoint,
    codisjoint_iff.2 (by rw [← sup_assoc]; exact D.isCompl_sup.sup_eq_top)⟩

/-- The Lie algebra of `A N` contains `𝔞 + 𝔫`. -/
private theorem 𝔞_sup_𝔫_le :
    D.𝔞 ⊔ D.𝔫.toSubmodule ≤ (lieSubalgebraOfSubgroup (I := I) (D.A ⊔ D.N)).toSubmodule := by
  refine sup_le (fun X hX ↦ mem_lieSubalgebraOfSubgroup_of_forall fun t ↦
    Subgroup.mem_sup_left (D.lieExp_mem_A (D.𝔞.smul_mem t hX))) ?_
  exact lieSubalgebraOfSubgroup_mono le_sup_right

/-- `K A N` is a neighbourhood of `1`. -/
private theorem mul_mem_nhds_one : (D.K : Set G) * ((D.A ⊔ D.N : Subgroup G) : Set G) ∈ 𝓝 1 := by
  have h := Submodule.isLocalDiffeomorphAt_lieExpMulLieExp_zero_of_isCompl (I := I) (G := G) _ _
    D.isCompl_lieSubalgebraOfSubgroup_K_𝔞_sup_𝔫
  dsimp only at h
  have hmem := h.localInverse_open_source.mem_nhds h.localInverse_mem_source
  rw [Submodule.lieExpMulLieExp_zero] at hmem
  refine Filter.mem_of_superset hmem fun g hg ↦ ?_
  have hg' := h.localInverse_right_inv hg
  rw [Submodule.lieExpMulLieExp_apply] at hg'
  rw [← hg']
  exact Set.mul_mem_mul
    (lieExp_mem_of_mem_lieSubalgebraOfSubgroup D.cartan.isCompact_fixedSubgroup.isClosed
      (h.localInverse g).1.property)
    (lieExp_mem_of_mem_lieSubalgebraOfSubgroup D.isClosed_A_sup_N
      (D.𝔞_sup_𝔫_le (h.localInverse g).2.property))

/-- `K A N` is open and closed. -/
private theorem isClopen_mul : IsClopen ((D.K : Set G) * ((D.A ⊔ D.N : Subgroup G) : Set G)) := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  refine ⟨D.isClosed_A_sup_N.mul_left_of_isCompact D.cartan.isCompact_fixedSubgroup, ?_⟩
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨k, hk, s, hs, rfl⟩
  have h := ((Homeomorph.mulLeft k).trans (Homeomorph.mulRight s)).isOpenMap.image_mem_nhds
    D.mul_mem_nhds_one
  refine Filter.mem_of_superset (by simpa using h) ?_
  rintro _ ⟨_, ⟨k', hk', s', hs', rfl⟩, rfl⟩
  exact ⟨k * k', mul_mem hk hk', s' * s, mul_mem hs' hs, by simp [mul_assoc]⟩

/-- **Existence in the Iwasawa decomposition**: `K A N = G`. -/
theorem coe_K_mul_coe_A_sup_N_eq_univ :
    (D.K : Set G) * ((D.A ⊔ D.N : Subgroup G) : Set G) = Set.univ := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  refine Set.eq_univ_of_forall fun g ↦ ?_
  obtain ⟨⟨k, X⟩, rfl⟩ := D.cartan.cartanHomeomorph.surjective g
  rw [CartanInvolution.cartanHomeomorph_apply]
  -- the path `t ↦ k * exp (t X)` starts in `K`
  have hc : Continuous fun t : ℝ ↦ (k : G) * lieExp (t • (X : LeftInvariantDerivation I G)) :=
    continuous_const.mul (continuous_lieExp_smul _)
  have h := (D.isClopen_mul.preimage hc).eq_univ
    ⟨0, k, k.property, 1, one_mem _, by simp⟩
  have h1 : (1 : ℝ) ∈ (Set.univ : Set ℝ) := Set.mem_univ 1
  rw [← h] at h1
  simpa using h1

/-- The Iwasawa decomposition in exponential coordinates: `(k, X, Y) ↦ k * exp X * exp Y` is a
bijection from `K × 𝔞 × 𝔫` onto `G`. -/
theorem bijective_mul_lieExp_mul_lieExp :
    Function.Bijective fun p : D.K × D.𝔞 × D.𝔫.toSubmodule ↦
      (p.1 : G) * lieExp (p.2.1 : LeftInvariantDerivation I G) *
        lieExp (p.2.2 : LeftInvariantDerivation I G) := by
  refine ⟨D.injective_mul_lieExp_mul_lieExp, fun g ↦ ?_⟩
  obtain ⟨k, hk, s, hs, rfl⟩ := D.coe_K_mul_coe_A_sup_N_eq_univ.symm ▸ Set.mem_univ g
  obtain ⟨X, hX, Y, hY, rfl⟩ := D.mem_A_sup_N.1 hs
  exact ⟨(⟨k, hk⟩, ⟨X, hX⟩, ⟨Y, hY⟩), mul_assoc _ _ _⟩

/-! ### The product map `K × A × N → G` -/

/-- **Iwasawa decomposition**: `(k, a, n) ↦ k * a * n` is a bijection from `K × A × N` onto `G`. -/
theorem bijective_mul_mul :
    Function.Bijective fun p : D.K × D.A × D.N ↦ (p.1 : G) * (p.2.1 : G) * (p.2.2 : G) := by
  constructor
  · rintro ⟨k, a, n⟩ ⟨k', a', n'⟩ hp
    obtain ⟨X, hX, ha⟩ := D.mem_A.1 a.property
    obtain ⟨X', hX', ha'⟩ := D.mem_A.1 a'.property
    obtain ⟨Y, hY, hn⟩ := D.mem_N.1 n.property
    obtain ⟨Y', hY', hn'⟩ := D.mem_N.1 n'.property
    dsimp only at hp
    rw [← ha, ← hn, ← ha', ← hn'] at hp
    have := D.injective_mul_lieExp_mul_lieExp (a₁ := (k, ⟨X, hX⟩, ⟨Y, hY⟩))
      (a₂ := (k', ⟨X', hX'⟩, ⟨Y', hY'⟩)) hp
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact Prod.ext rfl (Prod.ext (Subtype.ext (ha.symm.trans ha'))
      (Subtype.ext (hn.symm.trans hn')))
  · intro g
    obtain ⟨⟨k, X, Y⟩, rfl⟩ := D.bijective_mul_lieExp_mul_lieExp.2 g
    exact ⟨(k, ⟨_, D.lieExp_mem_A X.property⟩, ⟨_, D.mem_N.2 ⟨Y, Y.property, rfl⟩⟩), rfl⟩

/-- The factors of the Iwasawa decomposition as functions on `G`. -/
private def factors : D.K × D.A × D.N ≃ G := Equiv.ofBijective _ D.bijective_mul_mul

private theorem factors_apply (p : D.K × D.A × D.N) :
    D.factors p = (p.1 : G) * (p.2.1 : G) * (p.2.2 : G) := rfl

/-- The `K`, `A` and `N` factors are smooth functions on `G`. -/
private theorem contMDiff_factors_symm :
    ContMDiff I I ∞ (fun g ↦ ((D.factors.symm g).1 : G)) ∧
      ContMDiff I I ∞ (fun g ↦ ((D.factors.symm g).2.1 : G)) ∧
      ContMDiff I I ∞ (fun g ↦ ((D.factors.symm g).2.2 : G)) := by
  obtain ⟨a, u, ha, hu, h⟩ := D.exists_contMDiff_coordinates
  have key (g : G) : ((D.factors.symm g).2.1 : G) = lieExp (a g : LeftInvariantDerivation I G) ∧
      ((D.factors.symm g).2.2 : G) = lieExp (u g : LeftInvariantDerivation I G) := by
    obtain ⟨⟨k, X, Y⟩, rfl⟩ := D.bijective_mul_lieExp_mul_lieExp.2 g
    have h' : D.factors.symm ((k : G) * lieExp (X : LeftInvariantDerivation I G) *
        lieExp (Y : LeftInvariantDerivation I G)) =
        (k, ⟨_, D.lieExp_mem_A X.property⟩, ⟨_, D.mem_N.2 ⟨Y, Y.property, rfl⟩⟩) :=
      (Equiv.symm_apply_eq _).2 rfl
    dsimp only
    rw [h', (h k k.property X Y).1, (h k k.property X Y).2]
    exact ⟨rfl, rfl⟩
  have hA : ContMDiff I I ∞ (fun g ↦ ((D.factors.symm g).2.1 : G)) :=
    (contMDiff_lieExp.comp (D.𝔞.subtypeL.contDiff.contMDiff.comp ha)).congr fun g ↦ (key g).1
  have hN : ContMDiff I I ∞ (fun g ↦ ((D.factors.symm g).2.2 : G)) :=
    (contMDiff_lieExp.comp (D.𝔫.toSubmodule.subtypeL.contDiff.contMDiff.comp hu)).congr
      fun g ↦ (key g).2
  refine ⟨((contMDiff_id.mul hN.inv).mul hA.inv).congr fun g ↦ ?_, hA, hN⟩
  have hg := D.factors.apply_symm_apply g
  rw [factors_apply] at hg
  exact (eq_mul_inv_iff_mul_eq.2 (eq_mul_inv_iff_mul_eq.2 hg))

/-- **The Iwasawa decomposition** `(k, a, n) ↦ k * a * n` as a homeomorphism from `K × A × N` onto
`G`. -/
def iwasawaHomeomorph : D.K × D.A × D.N ≃ₜ G where
  toEquiv := D.factors
  continuous_toFun := by
    have := topologicalGroup_of_lieGroup (G := G) I ∞
    exact ((continuous_subtypeVal.comp continuous_fst).mul
      (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd))).mul
      (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))
  continuous_invFun :=
    let h := D.contMDiff_factors_symm
    (h.1.continuous.subtype_mk _).prodMk
      ((h.2.1.continuous.subtype_mk _).prodMk (h.2.2.continuous.subtype_mk _))

@[simp]
theorem iwasawaHomeomorph_apply (p : D.K × D.A × D.N) :
    D.iwasawaHomeomorph p = (p.1 : G) * (p.2.1 : G) * (p.2.2 : G) :=
  D.factors_apply p

section Smooth

variable {EK EA EN : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [NormedAddCommGroup EA]
  [NormedSpace ℝ EA] [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HK HA HN : Type*} [TopologicalSpace HK] [TopologicalSpace HA] [TopologicalSpace HN]
  {IK : ModelWithCorners ℝ EK HK} {IA : ModelWithCorners ℝ EA HA} {IN : ModelWithCorners ℝ EN HN}
  [ChartedSpace HK D.K] [ChartedSpace HA D.A] [ChartedSpace HN D.N]

/-- **The smooth Iwasawa decomposition**: `(k, a, n) ↦ k * a * n` is a diffeomorphism from
`K × A × N` onto `G`, for all smooth structures on `K`, `A` and `N` for which the inclusions into
`G` are smooth embeddings. -/
def iwasawaDiffeomorph (hK : IsSmoothEmbedding IK I ∞ (Subtype.val : D.K → G))
    (hA : IsSmoothEmbedding IA I ∞ (Subtype.val : D.A → G))
    (hN : IsSmoothEmbedding IN I ∞ (Subtype.val : D.N → G)) :
    (D.K × D.A × D.N) ≃ₘ^∞⟮IK.prod (IA.prod IN), I⟯ G where
  toEquiv := D.iwasawaHomeomorph.toEquiv
  contMDiff_toFun := (((hK.contMDiff.comp contMDiff_fst).mul
    (hA.contMDiff.comp (contMDiff_fst.comp contMDiff_snd))).mul
    (hN.contMDiff.comp (contMDiff_snd.comp contMDiff_snd))).congr D.iwasawaHomeomorph_apply
  contMDiff_invFun :=
    let h := D.contMDiff_factors_symm
    (hK.contMDiff_iff_comp.2 h.1).prodMk
      ((hA.contMDiff_iff_comp.2 h.2.1).prodMk (hN.contMDiff_iff_comp.2 h.2.2))

@[simp]
theorem coe_iwasawaDiffeomorph (hK : IsSmoothEmbedding IK I ∞ (Subtype.val : D.K → G))
    (hA : IsSmoothEmbedding IA I ∞ (Subtype.val : D.A → G))
    (hN : IsSmoothEmbedding IN I ∞ (Subtype.val : D.N → G)) :
    ⇑(D.iwasawaDiffeomorph hK hA hN) = D.iwasawaHomeomorph :=
  (rfl)

@[simp]
theorem coe_iwasawaDiffeomorph_symm (hK : IsSmoothEmbedding IK I ∞ (Subtype.val : D.K → G))
    (hA : IsSmoothEmbedding IA I ∞ (Subtype.val : D.A → G))
    (hN : IsSmoothEmbedding IN I ∞ (Subtype.val : D.N → G)) :
    ⇑(D.iwasawaDiffeomorph hK hA hN).symm = D.iwasawaHomeomorph.symm :=
  (rfl)

end Smooth

end IwasawaData

/-- **The Iwasawa decomposition** `G = K A N`: for an Iwasawa triple `(K, A, N)` of a real Lie group
`G`, every `g : G` is `k * a * n` for unique `k ∈ K`, `a ∈ A` and `n ∈ N`. -/
theorem iwasawaDecomposition {K A N : Subgroup G} (hKAN : IsIwasawaTriple I K A N) (g : G) :
    ∃! p : K × A × N, g = (p.1 : G) * (p.2.1 : G) * (p.2.2 : G) := by
  obtain ⟨D, rfl, rfl, rfl⟩ := isIwasawaTriple_iff.1 hKAN
  simpa only [eq_comm] using D.bijective_mul_mul.existsUnique g

/-- **The factors of the Iwasawa decomposition are smooth**: for an Iwasawa triple `(K, A, N)` there
are smooth maps `κ`, `α`, `ν` from `G` to `G` whose values at `k * a * n` are `k`, `a` and `n`. -/
theorem IsIwasawaTriple.exists_contMDiff_factors {K A N : Subgroup G}
    (hKAN : IsIwasawaTriple I K A N) :
    ∃ κ α ν : G → G, ContMDiff I I ∞ κ ∧ ContMDiff I I ∞ α ∧ ContMDiff I I ∞ ν ∧
      ∀ k ∈ K, ∀ a ∈ A, ∀ n ∈ N,
        κ (k * a * n) = k ∧ α (k * a * n) = a ∧ ν (k * a * n) = n := by
  obtain ⟨D, rfl, rfl, rfl⟩ := isIwasawaTriple_iff.1 hKAN
  obtain ⟨hκ, hα, hν⟩ := D.contMDiff_factors_symm
  refine ⟨_, _, _, hκ, hα, hν, fun k hk a ha n hn ↦ ?_⟩
  have h : D.factors.symm (k * a * n) = (⟨k, hk⟩, ⟨a, ha⟩, ⟨n, hn⟩) :=
    (Equiv.symm_apply_eq _).2 rfl
  simp only [h, and_self]

/-- The subgroup `N` of an Iwasawa triple is nilpotent. -/
theorem IsIwasawaTriple.isNilpotent_N {K A N : Subgroup G} (hKAN : IsIwasawaTriple I K A N) :
    Group.IsNilpotent N := by
  obtain ⟨D, rfl, rfl, rfl⟩ := isIwasawaTriple_iff.1 hKAN
  exact D.isNilpotent_N

end TauCeti.Lie
