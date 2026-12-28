/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Contractible
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.AlgebraicTopology.Singular.Relative

/-!
# Singular chains supported in a subset

The integral singular chains of a space `X` supported in a subset `U` are the image of the chains
of the subspace `U`; the inclusion of `U` is injective on chains, so they are the chains of `U`. The
chains whose boundary is supported in `U` are the relative cycles of the pair `(X, U)`.

## Main definitions

* `TauCeti.singularChainsIn U n`: the integral singular `n`-chains supported in `U`.
* `TauCeti.singularRelativeCycles U n`: the integral singular `n`-chains with boundary supported in
  `U`.

## Main results

* `TauCeti.singularChains_map_subtypeVal_f_injective`: the inclusion of a subspace is injective on
  chains.
* `TauCeti.exists_mem_singularChainsIn_d_eq`: cycles in a contractible subspace bound there.
-/

public section

noncomputable section

open CategoryTheory Set

namespace TauCeti

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Chains supported in a subset -/

/-- The integral singular `n`-chains of `X` supported in a subset `U`: the image of the chains of
the subspace `U`. -/
def singularChainsIn (U : Set X) (n : ℕ) :
    Submodule ℤ (((singularChains ℤ).obj (TopCat.of X)).X n) :=
  LinearMap.range (((singularChains ℤ).map
    (TopCat.ofHom (ContinuousMap.subtypeVal U))).f n).hom

/-- A chain is supported in `U` exactly when it comes from a chain of the subspace `U`. -/
theorem mem_singularChainsIn_iff {U : Set X} {n : ℕ}
    {c : ((singularChains ℤ).obj (TopCat.of X)).X n} :
    c ∈ singularChainsIn U n ↔ ∃ a, ((singularChains ℤ).map
      (TopCat.ofHom (ContinuousMap.subtypeVal U))).f n a = c :=
  Iff.rfl

/-- A continuous map with values in `U` pushes chains forward to chains supported in `U`. -/
theorem map_f_mem_singularChainsIn_of_forall {U : Set X} (f : C(Y, X)) (hf : ∀ y, f y ∈ U)
    {n : ℕ} (c : ((singularChains ℤ).obj (TopCat.of Y)).X n) :
    ((singularChains ℤ).map (TopCat.ofHom f)).f n c ∈ singularChainsIn U n := by
  let g : C(Y, U) := ⟨fun y ↦ ⟨f y, hf y⟩, by fun_prop⟩
  have h : TopCat.ofHom f = TopCat.ofHom g ≫ TopCat.ofHom (ContinuousMap.subtypeVal U) := by
    rw [← TopCat.ofHom_comp]
    exact congrArg TopCat.ofHom (ContinuousMap.ext fun _ ↦ rfl)
  refine ⟨((singularChains ℤ).map (TopCat.ofHom g)).f n c, ?_⟩
  rw [h, Functor.map_comp, HomologicalComplex.comp_f, ModuleCat.comp_apply]

/-- A continuous map sending `V` into `U` pushes chains supported in `V` forward to chains
supported in `U`. -/
theorem map_f_mem_singularChainsIn {V : Set Y} {U : Set X} (f : C(Y, X)) (hf : MapsTo f V U)
    {n : ℕ} {c : ((singularChains ℤ).obj (TopCat.of Y)).X n} (hc : c ∈ singularChainsIn V n) :
    ((singularChains ℤ).map (TopCat.ofHom f)).f n c ∈ singularChainsIn U n := by
  obtain ⟨a, rfl⟩ := hc
  have h := map_f_mem_singularChainsIn_of_forall (f.comp (ContinuousMap.subtypeVal V))
    (fun v ↦ hf v.property) a
  rwa [TopCat.ofHom_comp, Functor.map_comp, HomologicalComplex.comp_f, ModuleCat.comp_apply] at h

/-- Chains supported in a subset are supported in every larger subset. -/
theorem singularChainsIn_mono {U V : Set X} (h : U ⊆ V) (n : ℕ) :
    singularChainsIn U n ≤ singularChainsIn V n := by
  rintro _ ⟨a, rfl⟩
  exact map_f_mem_singularChainsIn_of_forall _ (fun u ↦ h u.property) a

/-- The boundary of a chain supported in `U` is supported in `U`. -/
theorem d_mem_singularChainsIn {U : Set X} {m n : ℕ}
    {c : ((singularChains ℤ).obj (TopCat.of X)).X m} (hc : c ∈ singularChainsIn U m) :
    ((singularChains ℤ).obj (TopCat.of X)).d m n c ∈ singularChainsIn U n := by
  obtain ⟨a, rfl⟩ := hc
  exact ⟨((singularChains ℤ).obj (TopCat.of U)).d m n a,
    (HomologicalComplex.Hom.comm_apply _ m n a).symm⟩

/-- The chain of a path in `U` is supported in `U`. -/
theorem pathChain_mem_singularChainsIn {U : Set X} (γ : C(unitInterval, X))
    (hγ : ∀ t, γ t ∈ U) : pathChain ℤ (X := TopCat.of X) γ ∈ singularChainsIn U 1 := by
  have h := map_f_mem_singularChainsIn_of_forall γ hγ
    (pathChain ℤ (X := TopCat.of unitInterval) (ContinuousMap.id _))
  rwa [singularChains_map_f_pathChain, ConcreteCategory.hom_ofHom, ContinuousMap.comp_id] at h

/-- The inclusion of a subspace is injective on singular chains. -/
theorem singularChains_map_subtypeVal_f_injective (S : Set X) (n : ℕ) :
    Function.Injective (((singularChains ℤ).map
      (TopCat.ofHom (ContinuousMap.subtypeVal S))).f n) :=
  -- The map of the pair `(X, S)` is by definition the inclusion of `S`.
  ((TopPair.ofSubset (X := TopCat.of X) S).shortExact_singularChainComplexShortComplex
    (ModuleCat.of ℤ ℤ)).moduleCat_injective_f_f n

/-- A positive-degree cycle supported in a contractible subspace is the boundary of a chain
supported there. -/
theorem exists_mem_singularChainsIn_d_eq {S : Set X} [ContractibleSpace S] {n : ℕ}
    {z : ((singularChains ℤ).obj (TopCat.of X)).X (n + 1)} (hz : z ∈ singularChainsIn S (n + 1))
    (hdz : ((singularChains ℤ).obj (TopCat.of X)).d (n + 1) n z = 0) :
    ∃ w ∈ singularChainsIn S (n + 2),
      ((singularChains ℤ).obj (TopCat.of X)).d (n + 2) (n + 1) w = z := by
  obtain ⟨a, rfl⟩ := mem_singularChainsIn_iff.1 hz
  obtain ⟨w, rfl⟩ := singularChains_exists_d_eq_of_d_eq_zero (TopCat.of S) n a
    (singularChains_map_subtypeVal_f_injective S n (by
      rw [← HomologicalComplex.Hom.comm_apply, hdz, map_zero]))
  exact ⟨_, mem_singularChainsIn_iff.2 ⟨w, rfl⟩, HomologicalComplex.Hom.comm_apply _ _ _ w⟩

/-! ### Chains with boundary supported in a subset -/

/-- The integral singular `n`-chains of `X` whose boundary is supported in `U`: the relative
cycles of the pair `(X, U)` in degree `n`. The boundary of a `0`-chain is zero, so every `0`-chain
is one. -/
def singularRelativeCycles (U : Set X) :
    (n : ℕ) → Submodule ℤ (((singularChains ℤ).obj (TopCat.of X)).X n)
  | 0 => ⊤
  | n + 1 => (singularChainsIn U n).comap (((singularChains ℤ).obj (TopCat.of X)).d (n + 1) n).hom

/-- Every `0`-chain is a relative cycle. -/
@[simp]
theorem singularRelativeCycles_zero (U : Set X) : singularRelativeCycles U 0 = ⊤ :=
  (rfl)

/-- A positive-degree chain is a relative cycle of `(X, U)` when its boundary is supported in
`U`. -/
@[simp]
theorem mem_singularRelativeCycles_iff {U : Set X} {n : ℕ}
    {b : ((singularChains ℤ).obj (TopCat.of X)).X (n + 1)} :
    b ∈ singularRelativeCycles U (n + 1) ↔
      ((singularChains ℤ).obj (TopCat.of X)).d (n + 1) n b ∈ singularChainsIn U n :=
  Iff.rfl

/-- Enlarging `U` enlarges the relative cycles of `(X, U)`. -/
theorem singularRelativeCycles_mono {U V : Set X} (h : U ⊆ V) (n : ℕ) :
    singularRelativeCycles U n ≤ singularRelativeCycles V n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact Submodule.comap_mono (singularChainsIn_mono h n)

/-- Chains supported in `U` have boundary supported in `U`. -/
theorem singularChainsIn_le_singularRelativeCycles (U : Set X) (n : ℕ) :
    singularChainsIn U n ≤ singularRelativeCycles U n := by
  cases n with
  | zero => exact le_top
  | succ n => exact fun _ hc ↦ d_mem_singularChainsIn hc

/-- A map of pairs `(Y, V) → (X, U)` pushes relative cycles forward to relative cycles. -/
theorem map_f_mem_singularRelativeCycles {V : Set Y} {U : Set X} (f : C(Y, X))
    (hf : MapsTo f V U) {n : ℕ} {b : ((singularChains ℤ).obj (TopCat.of Y)).X n}
    (hb : b ∈ singularRelativeCycles V n) :
    ((singularChains ℤ).map (TopCat.ofHom f)).f n b ∈ singularRelativeCycles U n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    rw [mem_singularRelativeCycles_iff, HomologicalComplex.Hom.comm_apply]
    exact map_f_mem_singularChainsIn f hf hb

end TauCeti
