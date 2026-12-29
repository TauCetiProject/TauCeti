/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Lie.Cohomology.Relative.Basic
public import TauCeti.Algebra.Lie.ExteriorPower.LieModule
public import TauCeti.Algebra.Lie.UniversalEnveloping.Induced.FrobeniusReciprocity

/-!
# The relative standard complex of a pair of Lie algebras

Let `H` be a Lie subalgebra of a Lie algebra `L` over a commutative ring `R`, and let `U = U(L)`
and `U(H)` be their universal enveloping algebras. `H` acts on `L/H` by the bracket and on its
exterior powers by derivations (`exteriorPower.LieAction.instLieRingModule`), so `⋀ᵏ(L/H)` is a
`U(H)`-module. The relative standard complex of the pair `(L, H)` is the chain complex of left
`U`-modules `⋯ → U ⊗_{U(H)} ⋀²(L/H) → U ⊗_{U(H)} (L/H) → U ⊗_{U(H)} ⋀⁰(L/H)`, with the induced
module `U ⊗_{U(H)} ⋀ᵏ(L/H)` in degree `k` and the differential
`d(u ⊗ [x₀] ∧ ⋯ ∧ [xₖ]) = ∑ i, (-1)^i u xᵢ ⊗ [x₀] ∧ ⋯ x̂ᵢ ⋯ ∧ [xₖ]`
`  + ∑_{i < j} (-1)^(i + j) u ⊗ [⁅xᵢ, xⱼ⁆] ∧ [x₀] ∧ ⋯ x̂ᵢ ⋯ x̂ⱼ ⋯ ∧ [xₖ]`,
where `[x]` is the class of `x ∈ L` in `L/H`. The tensor products over `U(H)` are extensions of
scalars `TauCeti.BalancedExtension` along the algebra map `U(H) → U` induced by the inclusion
`H → L`. For `H = 0`, where `U(H) = R`, it is the standard complex `U ⊗ ⋀ᵏ L` of `L`. When `H` and
`L/H` are free over `R`, for instance over a field, the complex augmented by
`U ⊗_{U(H)} ⋀⁰(L/H) → R` is a resolution of the trivial module `R`. Exactness in positive degrees
is proved in `TauCeti.Algebra.Lie.Cohomology.Relative.StandardComplex.Exact` when `H` has a
complement which is a Lie subalgebra, both free over `R`; the general case and the augmentation
are not treated.

A `U`-linear map out of `U ⊗_{U(H)} ⋀ᵏ(L/H)` is determined by its values on the generators
`1 ⊗ [x₁] ∧ ⋯ ∧ [xₖ]` (`TauCeti.LieAlgebra.relativeStandardComplex.hom_ext`), which form a relative
cochain of the pair `(L, H)`: by Frobenius reciprocity, the `U`-linear maps to a `U`-module `M` are
the relative `k`-cochains with coefficients in `M`
(`TauCeti.LieAlgebra.relativeStandardComplex.homEquiv`). The differential is defined through this
dictionary: it is the `U`-linear map whose cochain is the Chevalley–Eilenberg differential of the
cochain of generators `x₁, …, xₖ ↦ 1 ⊗ [x₁] ∧ ⋯ ∧ [xₖ]`, for the action of `L` on
`U ⊗_{U(H)} ⋀ᵏ(L/H)` by left multiplication. By the naturality of the Chevalley–Eilenberg
differential, composing with the differential is then the differential of relative cochains
(`TauCeti.LieAlgebra.relativeStandardComplex.homEquiv_comp_d`), so `Hom_U(-, M)` turns the relative
standard complex into the relative Chevalley–Eilenberg complex of `M`, and `d ∘ d = 0` follows from
`TauCeti.LieModule.Cohomology.d_d`.

The `U(H)`-module structure of `⋀ᵏ(L/H)` and the Lie module structures involved are scoped
instances: `open scoped TauCeti.LieAlgebra.relativeStandardComplex` activates the first,
`open scoped exteriorPower.LieAction` the action of `H` on `⋀ᵏ(L/H)`, and
`open scoped TauCeti.BalancedExtension.LieAction` the action of `L` on `U ⊗_{U(H)} ⋀ᵏ(L/H)`.

## Main definitions

* `TauCeti.LieAlgebra.relativeStandardComplex.instModule`: the scoped `U(H)`-module structure of
  `⋀ᵏ(L/H)`.
* `TauCeti.LieAlgebra.relativeStandardComplex.homEquiv`: `U`-linear maps
  `U ⊗_{U(H)} ⋀ᵏ(L/H) → M` are the relative `k`-cochains with values in `M`.
* `TauCeti.LieAlgebra.relativeStandardComplex.d`: the differential
  `U ⊗_{U(H)} ⋀ᵏ⁺¹(L/H) → U ⊗_{U(H)} ⋀ᵏ(L/H)`.
* `TauCeti.LieAlgebra.relativeStandardComplex`: the relative standard complex, a chain complex of
  `U`-modules.

## Main results

* `TauCeti.LieAlgebra.relativeStandardComplex.homEquiv_comp_d`: under `homEquiv`, composing with
  the differential is the differential of relative cochains.
* `TauCeti.LieAlgebra.relativeStandardComplex.d_comp_d`: the differential squares to zero.
* `TauCeti.LieAlgebra.relativeStandardComplex.d_zero_tmul_ιMulti`,
  `TauCeti.LieAlgebra.relativeStandardComplex.d_succ_tmul_ιMulti`: the formula for the
  differential.
* `TauCeti.LieAlgebra.relativeStandardComplex_exactAt_succ_iff`: the complex is exact in degree
  `k + 1` exactly when the differentials into and out of that degree are exact.

## References

* G. Hochschild, *Relative homological algebra*, Trans. Amer. Math. Soc. 82 (1956), 246–269.
* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category `O`*, GSM 94,
  §§6.1–6.3.
* A. W. Knapp and D. A. Vogan, Jr., *Cohomological Induction and Unitary Representations*,
  Princeton University Press, 1995, Chapter II, §§7–10.
-/

public section

open TauCeti

open scoped exteriorPower.LieAction BalancedExtension.LieAction

namespace TauCeti.LieAlgebra

universe u v w

variable (R : Type u) {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]
  (H : LieSubalgebra R L)

local notation "U" => _root_.UniversalEnvelopingAlgebra R L
local notation "UH" => _root_.UniversalEnvelopingAlgebra R H
local notation "Φ" => RingHomClass.toRingHom (UniversalEnvelopingAlgebra.map R H.incl)
local notation "Q" => L ⧸ H.toLieSubmodule

namespace relativeStandardComplex

/-- `U(H)` acts on `⋀ᵏ(L/H)` through the action of `H` on `L/H` by the bracket, extended to the
exterior powers by derivations. Scoped, like the action of `H` on `⋀ᵏ(L/H)` it comes from. -/
noncomputable scoped instance instModule (k : ℕ) : Module UH (⋀[R]^k Q) :=
  UniversalEnvelopingAlgebra.asModule R H _

/-- The action of `U(H)` on `⋀ᵏ(L/H)` is compatible with the ground ring. -/
scoped instance instIsScalarTower (k : ℕ) : IsScalarTower R UH (⋀[R]^k Q) :=
  UniversalEnvelopingAlgebra.isScalarTower_asModule R H _

variable {R H}

section HomEquiv

variable {M : Type w} [AddCommGroup M] [Module R M]
  [Module (_root_.UniversalEnvelopingAlgebra R L) M]
  [IsScalarTower R (_root_.UniversalEnvelopingAlgebra R L) M] [LieRingModule L M] [LieModule R L M]

variable (H) in
/-- **`U(L)`-linear maps out of `U(L) ⊗_{U(H)} ⋀ᵏ(L/H)` are the relative `k`-cochains.** For a
`U(L)`-module `M` whose `L`-module structure is the action of the canonical generators, a
`U(L)`-linear map `f` to `M` gives the relative cochain `x₁, …, xₖ ↦ f (1 ⊗ [x₁] ∧ ⋯ ∧ [xₖ])`, and
every relative cochain arises from exactly one `f`. This is Frobenius reciprocity
(`LieSubalgebra.balancedExtensionLieHomEquiv`) followed by the universal property of `⋀ᵏ(L/H)`:
the relative cochains are the `H`-invariant alternating maps on `L/H`
(`LieModule.Cohomology.relativeCochainsEquiv`). -/
noncomputable def homEquiv
    (hM : ∀ (x : L) (m : M), _root_.UniversalEnvelopingAlgebra.ι R x • m = ⁅x, m⁆) (k : ℕ) :
    (BalancedExtension Φ (⋀[R]^k Q) →ₗ[U] M) ≃ₗ[R]
      LieModule.Cohomology.relativeCochains R M H k :=
  (UniversalEnvelopingAlgebra.lieModuleHomEquiv BalancedExtension.LieAction.ι_smul hM).symm ≪≫ₗ
    H.balancedExtensionLieHomEquiv (UniversalEnvelopingAlgebra.asModule_ι_smul R H _) ≪≫ₗ
    LieModule.maxTrivLinearMapEquivLieModuleHom.symm ≪≫ₗ
    (LieModule.maxTrivEquiv
      exteriorPower.LieAction.alternatingMapLieModuleEquiv.symm).toLinearEquiv ≪≫ₗ
    LieModule.Cohomology.relativeCochainsEquiv R M H k

/-- The relative cochain of a `U(L)`-linear map `f` is `x₁, …, xₖ ↦ f (1 ⊗ [x₁] ∧ ⋯ ∧ [xₖ])`. -/
@[simp]
theorem homEquiv_apply
    (hM : ∀ (x : L) (m : M), _root_.UniversalEnvelopingAlgebra.ι R x • m = ⁅x, m⁆) {k : ℕ}
    (f : BalancedExtension Φ (⋀[R]^k Q) →ₗ[U] M) (v : Fin k → L) :
    (homEquiv H hM k f : L [⋀^Fin k]→ₗ[R] M) v =
      f (BalancedExtension.tmul Φ 1
        (exteriorPower.ιMulti R k fun i ↦ LieSubmodule.Quotient.mk (v i))) := by
  simp [homEquiv]

/-- The `U(L)`-linear map of a relative cochain `ω` sends `u ⊗ [x₁] ∧ ⋯ ∧ [xₖ]` to
`u • ω (x₁, …, xₖ)`. -/
@[simp]
theorem homEquiv_symm_apply_tmul
    (hM : ∀ (x : L) (m : M), _root_.UniversalEnvelopingAlgebra.ι R x • m = ⁅x, m⁆) {k : ℕ}
    (ω : LieModule.Cohomology.relativeCochains R M H k) (u : U) (v : Fin k → L) :
    (homEquiv H hM k).symm ω (BalancedExtension.tmul Φ u
      (exteriorPower.ιMulti R k fun i ↦ LieSubmodule.Quotient.mk (v i))) =
      u • (ω : L [⋀^Fin k]→ₗ[R] M) v := by
  rw [BalancedExtension.tmul_eq_smul_one_tmul, map_smul, ← homEquiv_apply hM,
    LinearEquiv.apply_symm_apply]

/-- **`U(L)`-linear maps out of `U(L) ⊗_{U(H)} ⋀ᵏ(L/H)` are determined by their values on the
generators** `1 ⊗ [x₁] ∧ ⋯ ∧ [xₖ]`. -/
@[ext high + 1]
theorem hom_ext {N : Type*} [AddCommGroup N] [Module U N] {k : ℕ}
    {f g : BalancedExtension Φ (⋀[R]^k Q) →ₗ[U] N}
    (h : ∀ v : Fin k → L,
      f (BalancedExtension.tmul Φ 1
        (exteriorPower.ιMulti R k fun i ↦ LieSubmodule.Quotient.mk (v i))) =
      g (BalancedExtension.tmul Φ 1
        (exteriorPower.ιMulti R k fun i ↦ LieSubmodule.Quotient.mk (v i)))) : f = g := by
  let := Module.compHom N (algebraMap R U)
  have := IsScalarTower.of_compHom R U N
  let := UniversalEnvelopingAlgebra.asLieRingModule R L N
  have := UniversalEnvelopingAlgebra.asLieModule R L N
  refine (homEquiv H (fun x n ↦ (UniversalEnvelopingAlgebra.asLieRingModule_bracket R L N x n).symm)
    k).injective <| Subtype.ext <| AlternatingMap.ext fun v ↦ ?_
  rw [homEquiv_apply, homEquiv_apply, h]

/-- `homEquiv` is natural in the target. -/
theorem homEquiv_comp {M' : Type*} [AddCommGroup M'] [Module R M'] [Module U M']
    [IsScalarTower R U M'] [LieRingModule L M'] [LieModule R L M']
    (hM : ∀ (x : L) (m : M), _root_.UniversalEnvelopingAlgebra.ι R x • m = ⁅x, m⁆)
    (hM' : ∀ (x : L) (m : M'), _root_.UniversalEnvelopingAlgebra.ι R x • m = ⁅x, m⁆) {k : ℕ}
    (g : M →ₗ[U] M') (f : BalancedExtension Φ (⋀[R]^k Q) →ₗ[U] M) :
    (homEquiv H hM' k (g ∘ₗ f) : L [⋀^Fin k]→ₗ[R] M') =
      (g.restrictScalars R).compAlternatingMap (homEquiv H hM k f) := by
  ext v
  simp

end HomEquiv

variable (R H) in
/-- The differential `U(L) ⊗_{U(H)} ⋀ᵏ⁺¹(L/H) → U(L) ⊗_{U(H)} ⋀ᵏ(L/H)` of the relative standard
complex: the `U(L)`-linear map that corresponds under `homEquiv` to the Chevalley–Eilenberg
differential of the relative cochain of generators `x₁, …, xₖ ↦ 1 ⊗ [x₁] ∧ ⋯ ∧ [xₖ]`, the cochain of
the identity map, for the action of `L` on `U(L) ⊗_{U(H)} ⋀ᵏ(L/H)` by left multiplication. Its
formula is `d_zero_tmul_ιMulti` and `d_succ_tmul_ιMulti`. -/
noncomputable def d (k : ℕ) :
    BalancedExtension Φ (⋀[R]^(k + 1) Q) →ₗ[U] BalancedExtension Φ (⋀[R]^k Q) :=
  (homEquiv H BalancedExtension.LieAction.ι_smul (k + 1)).symm <|
    LieModule.Cohomology.cochainSubcomplexD _
      (fun _ _ ↦ LieModule.Cohomology.d_mem_relativeCochains) k <|
      homEquiv H BalancedExtension.LieAction.ι_smul k LinearMap.id

/-- **`Hom_U(-, M)` turns the relative standard complex into the relative Chevalley–Eilenberg
complex.** For a `U(L)`-module `M` whose `L`-module structure is the action of the canonical
generators, the relative cochain of `f ∘ d` is the differential of the relative cochain of `f`. -/
theorem homEquiv_comp_d {M : Type w} [AddCommGroup M] [Module R M] [Module U M]
    [IsScalarTower R U M] [LieRingModule L M] [LieModule R L M]
    (hM : ∀ (x : L) (m : M), _root_.UniversalEnvelopingAlgebra.ι R x • m = ⁅x, m⁆) {k : ℕ}
    (f : BalancedExtension Φ (⋀[R]^k Q) →ₗ[U] M) :
    homEquiv H hM (k + 1) (f ∘ₗ d R H k) =
      LieModule.Cohomology.cochainSubcomplexD _
        (fun _ _ ↦ LieModule.Cohomology.d_mem_relativeCochains) k (homEquiv H hM k f) := by
  -- `f` intertwines the action of `L` on `U(L) ⊗_{U(H)} ⋀ᵏ(L/H)` by left multiplication with the
  -- bracket on `M`, so the naturality of the Chevalley–Eilenberg differential applies to `f` and
  -- the cochain of generators.
  have h := LieModule.Cohomology.compLinearMap_d_eq_compAlternatingMap_d (LieHom.id : L →ₗ⁅R⁆ L)
    (f := f.restrictScalars R) (ω := (homEquiv H hM k f : L [⋀^Fin k]→ₗ[R] M))
    (ω' := (homEquiv H BalancedExtension.LieAction.ι_smul k LinearMap.id : L [⋀^Fin k]→ₗ[R] _))
    (fun y m ↦ by
      rw [LieHom.id_apply, LinearMap.coe_restrictScalars, ← BalancedExtension.LieAction.ι_smul,
        map_smul, hM])
    (by ext v; simp)
  refine Subtype.ext ?_
  rw [homEquiv_comp BalancedExtension.LieAction.ι_smul hM, d, LinearEquiv.apply_symm_apply]
  ext v
  simpa using congr($h v).symm

variable (R H) in
/-- **The differential of the relative standard complex squares to zero.** -/
@[simp]
theorem d_comp_d (k : ℕ) : d R H k ∘ₗ d R H (k + 1) = 0 := by
  apply (homEquiv H BalancedExtension.LieAction.ι_smul (k + 2)).injective
  rw [homEquiv_comp_d BalancedExtension.LieAction.ι_smul, d, LinearEquiv.apply_symm_apply,
    map_zero]
  exact LinearMap.congr_fun
    (LieModule.Cohomology.cochainSubcomplexD_comp_cochainSubcomplexD _ _ k) _

/-- The differential `U(L) ⊗_{U(H)} (L/H) → U(L) ⊗_{U(H)} ⋀⁰(L/H)` in degree one:
`d(u ⊗ [x]) = u x ⊗ 1`. -/
@[simp]
theorem d_zero_tmul_ιMulti (u : U) (v : Fin 1 → L) :
    d R H 0 (BalancedExtension.tmul Φ u
      (exteriorPower.ιMulti R 1 fun i ↦ LieSubmodule.Quotient.mk (v i))) =
      BalancedExtension.tmul Φ (u * _root_.UniversalEnvelopingAlgebra.ι R (v 0))
        (exteriorPower.ιMulti R 0 ![]) := by
  simp [d, LieModule.Cohomology.d_zero_apply, Matrix.empty_eq]

/-- **The formula for the differential of the relative standard complex** in positive degree:
`d(u ⊗ [x₀] ∧ ⋯ ∧ [xₖ₊₁]) = ∑ i, (-1)^i u xᵢ ⊗ ⋯ x̂ᵢ ⋯ + ∑_{i < j} (-1)^(i + j) u ⊗ [⁅xᵢ, xⱼ⁆] ∧ ⋯`,
where the pairs `i < j` are written as `(i.castSucc, j.succ)` with `i ≤ j`. -/
theorem d_succ_tmul_ιMulti {k : ℕ} (u : U) (v : Fin (k + 2) → L) :
    d R H (k + 1) (BalancedExtension.tmul Φ u
      (exteriorPower.ιMulti R (k + 2) fun i ↦ LieSubmodule.Quotient.mk (v i))) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
          BalancedExtension.tmul Φ (u * _root_.UniversalEnvelopingAlgebra.ι R (v i))
            (exteriorPower.ιMulti R (k + 1) fun l ↦
              LieSubmodule.Quotient.mk (i.removeNth v l)) +
        ∑ i : Fin (k + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          BalancedExtension.tmul Φ u (exteriorPower.ιMulti R (k + 1) fun l ↦
            LieSubmodule.Quotient.mk (Matrix.vecCons ⁅v i.castSucc, v j.succ⁆
              (j.removeNth (i.castSucc.removeNth v)) l)) := by
  -- Keep the signs outside the tensors.
  simp [d, LieModule.Cohomology.d_succ_apply, Finset.smul_sum, smul_comm u,
    -BalancedExtension.smul_tmul']

end relativeStandardComplex

open scoped relativeStandardComplex

/-- **The relative standard complex** `⋯ → U(L) ⊗_{U(H)} ⋀²(L/H) → U(L) ⊗_{U(H)} (L/H) →
U(L) ⊗_{U(H)} ⋀⁰(L/H)` of a Lie subalgebra `H` of a Lie algebra `L`: the chain complex of
`U(L)`-modules with `U(L) ⊗_{U(H)} ⋀ᵏ(L/H)` in degree `k` and the differential
`relativeStandardComplex.d`. -/
noncomputable def relativeStandardComplex : ChainComplex (ModuleCat.{max u v} U) ℕ :=
  ChainComplex.of (fun k ↦ ModuleCat.of U (BalancedExtension Φ (⋀[R]^k Q)))
    (fun k ↦ ModuleCat.ofHom (relativeStandardComplex.d R H k)) fun k ↦ by
      rw [← ModuleCat.ofHom_comp, relativeStandardComplex.d_comp_d, ModuleCat.ofHom_zero]

/-- The degree `k` term of the relative standard complex is `U(L) ⊗_{U(H)} ⋀ᵏ(L/H)`. -/
@[simp]
theorem relativeStandardComplex_X (k : ℕ) :
    (relativeStandardComplex R H).X k = ModuleCat.of U (BalancedExtension Φ (⋀[R]^k Q)) := by
  rw [relativeStandardComplex, ChainComplex.of_X]

open CategoryTheory in
/-- The differential of the relative standard complex from degree `k + 1` to degree `k` is
`relativeStandardComplex.d`, once both terms are identified by `relativeStandardComplex_X`. -/
@[simp]
theorem relativeStandardComplex_d (k : ℕ) :
    eqToHom (relativeStandardComplex_X R H (k + 1)).symm ≫
        (relativeStandardComplex R H).d (k + 1) k ≫ eqToHom (relativeStandardComplex_X R H k) =
      ModuleCat.ofHom (relativeStandardComplex.d R H k) := by
  unfold relativeStandardComplex
  simp

open CategoryTheory in
/-- The relative standard complex is exact in degree `k + 1` exactly when the differentials
`U(L) ⊗_{U(H)} ⋀ᵏ⁺²(L/H) → U(L) ⊗_{U(H)} ⋀ᵏ⁺¹(L/H) → U(L) ⊗_{U(H)} ⋀ᵏ(L/H)` are exact. -/
theorem relativeStandardComplex_exactAt_succ_iff (k : ℕ) :
    (relativeStandardComplex R H).ExactAt (k + 1) ↔
      Function.Exact (relativeStandardComplex.d R H (k + 1)) (relativeStandardComplex.d R H k) := by
  rw [HomologicalComplex.exactAt_iff' _ (k + 1 + 1) (k + 1) k (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  unfold relativeStandardComplex
  simp

end TauCeti.LieAlgebra
