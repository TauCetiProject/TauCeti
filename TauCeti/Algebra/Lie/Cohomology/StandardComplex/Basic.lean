/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg
public import TauCeti.Algebra.Lie.UniversalEnveloping.Bialgebra
public import TauCeti.Algebra.Lie.UniversalEnveloping.Module
import TauCeti.Algebra.Lie.UniversalEnveloping.Augmentation.Basic

/-!
# The standard complex of a Lie algebra

Let `L` be a Lie algebra over a commutative ring `R` and `U = U(L)` its universal enveloping
algebra. The standard complex of `L` is the chain complex of left `U`-modules
`⋯ → U ⊗ ⋀² L → U ⊗ L → U`, with `U ⊗ ⋀ᵏ L` in degree `k` and the differential
`d(u ⊗ x₀ ∧ ⋯ ∧ xₖ) = ∑ i, (-1)^i u xᵢ ⊗ x₀ ∧ ⋯ x̂ᵢ ⋯ ∧ xₖ`
`  + ∑_{i < j} (-1)^(i + j) u ⊗ ⁅xᵢ, xⱼ⁆ ∧ x₀ ∧ ⋯ x̂ᵢ ⋯ x̂ⱼ ⋯ ∧ xₖ`.
When `L` is free over `R`, the complex augmented by the counit `U ⊗ ⋀⁰ L = U → R` is a free
resolution of the trivial module `R`, the standard (Chevalley–Eilenberg, or Koszul) resolution.
This file constructs the complex and its augmentation and proves exactness in degree zero, which
holds for every `L`: the image of `U ⊗ L → U` is the augmentation ideal. Exactness in positive
degrees rests on the Poincaré–Birkhoff–Witt theorem; for `L` free of finite rank it is proved in
`TauCeti.Algebra.Lie.Cohomology.StandardComplex.Exact`, through the reformulation
`TauCeti.LieAlgebra.standardComplex_exactAt_succ_iff` in terms of the differentials.

A `U`-linear map out of `U ⊗ ⋀ᵏ L` is determined by its values on the generators
`1 ⊗ x₁ ∧ ⋯ ∧ xₖ` (`TauCeti.LieAlgebra.standardComplex.hom_ext`), which form an alternating map:
the `U`-linear maps to a `U`-module `M` are the Chevalley–Eilenberg `k`-cochains of `L` with
coefficients in `M` (`TauCeti.LieAlgebra.standardComplex.homEquiv`). The differential is defined
through this dictionary: it is the `U`-linear map whose cochain is the Chevalley–Eilenberg
differential of the cochain of generators `x₁, …, xₖ ↦ 1 ⊗ x₁ ∧ ⋯ ∧ xₖ`, for the action of `L` on
`U ⊗ ⋀ᵏ L` by left multiplication. By the naturality of the Chevalley–Eilenberg differential,
composing with the differential is then the Chevalley–Eilenberg differential on cochains
(`TauCeti.LieAlgebra.standardComplex.homEquiv_comp_d`), so `Hom_U(-, M)` turns the standard
complex into the Chevalley–Eilenberg complex of `M`, and `d ∘ d = 0` follows from
`TauCeti.LieModule.Cohomology.d_d`.

## Main definitions

* `TauCeti.LieAlgebra.standardComplex.homEquiv`: `U`-linear maps `U ⊗ ⋀ᵏ L → M` are the
  `k`-cochains of `L` with values in `M`.
* `TauCeti.LieAlgebra.standardComplex.d`: the differential `U ⊗ ⋀ᵏ⁺¹ L → U ⊗ ⋀ᵏ L`.
* `TauCeti.LieAlgebra.standardComplex`: the standard complex, a chain complex of `U`-modules.
* `TauCeti.LieAlgebra.standardComplex.ε`: the augmentation `U ⊗ ⋀⁰ L → R`, semilinear over the
  counit `U → R`.

## Main results

* `TauCeti.LieAlgebra.standardComplex.homEquiv_comp_d`: under `homEquiv`, composing with the
  differential is the Chevalley–Eilenberg differential.
* `TauCeti.LieAlgebra.standardComplex.d_comp_d`: the differential squares to zero.
* `TauCeti.LieAlgebra.standardComplex.d_zero_tmul_ιMulti`,
  `TauCeti.LieAlgebra.standardComplex.d_succ_tmul_ιMulti`: the formula for the differential, and
  `TauCeti.LieAlgebra.standardComplex.d_one_tmul_ιMulti`: `d(u ⊗ x ∧ y) = u x ⊗ y - u y ⊗ x -
  u ⊗ ⁅x, y⁆`.
* `TauCeti.LieAlgebra.standardComplex_exactAt_succ_iff`: the complex is exact in degree `k + 1`
  exactly when the differentials into and out of that degree are exact.
* `TauCeti.LieAlgebra.standardComplex.exact_d_zero_ε`,
  `TauCeti.LieAlgebra.standardComplex.ε_surjective`: the augmented complex is exact in degree
  zero, that is, the image of `U ⊗ L → U` is the augmentation ideal.

## References

* C. Chevalley and S. Eilenberg, *Cohomology theory of Lie groups and Lie algebras*,
  Trans. Amer. Math. Soc. 63 (1948), 85–124.
* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton University Press, 1956,
  Chapter XIII.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  §7.7.
-/

public section

open TensorProduct

namespace TauCeti.LieAlgebra

universe u v w

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

local notation "U" => _root_.UniversalEnvelopingAlgebra R L

namespace standardComplex

/-- The generators `1 ⊗ x₁ ∧ ⋯ ∧ xₖ` of the degree `k` term `U(L) ⊗ ⋀ᵏ L` of the standard
complex, as an alternating map. -/
noncomputable def ιMulti (k : ℕ) : L [⋀^Fin k]→ₗ[R] U ⊗[R] ⋀[R]^k L :=
  (TensorProduct.mk R U (⋀[R]^k L) 1).compAlternatingMap (exteriorPower.ιMulti R k)

variable {R L} in
/-- The generator of `U(L) ⊗ ⋀ᵏ L` at `x₁, …, xₖ` is `1 ⊗ x₁ ∧ ⋯ ∧ xₖ`. -/
@[simp]
theorem ιMulti_apply (k : ℕ) (v : Fin k → L) :
    ιMulti R L k v = 1 ⊗ₜ exteriorPower.ιMulti R k v := by
  simp only [ιMulti, LinearMap.compAlternatingMap_apply, TensorProduct.mk_apply]

section HomEquiv

variable (M : Type w) [AddCommGroup M] [Module R M]
  [Module (_root_.UniversalEnvelopingAlgebra R L) M]
  [IsScalarTower R (_root_.UniversalEnvelopingAlgebra R L) M]

/-- **`U(L)`-linear maps out of `U(L) ⊗ ⋀ᵏ L` are the `k`-cochains.** A `U(L)`-linear map to `M`
is determined by its values `f (1 ⊗ x₁ ∧ ⋯ ∧ xₖ)` on the generators, and these can be prescribed
by an arbitrary alternating map. -/
noncomputable def homEquiv (k : ℕ) :
    (U ⊗[R] ⋀[R]^k L →ₗ[U] M) ≃ₗ[R] L [⋀^Fin k]→ₗ[R] M :=
  (AlgebraTensorModule.lift.equiv R U R U (⋀[R]^k L) M).symm ≪≫ₗ
    LinearMap.ringLmapEquivSelf U R (⋀[R]^k L →ₗ[R] M) ≪≫ₗ
    exteriorPower.alternatingMapLinearEquiv.symm

variable {R L M}

/-- The cochain of a `U(L)`-linear map `f` is `x₁, …, xₖ ↦ f (1 ⊗ x₁ ∧ ⋯ ∧ xₖ)`. -/
@[simp]
theorem homEquiv_apply {k : ℕ} (f : U ⊗[R] ⋀[R]^k L →ₗ[U] M) (v : Fin k → L) :
    homEquiv R L M k f v = f (1 ⊗ₜ exteriorPower.ιMulti R k v) := by
  simp [homEquiv, AlgebraTensorModule.lift.equiv]

/-- The `U(L)`-linear map of a cochain `ω` sends `u ⊗ x₁ ∧ ⋯ ∧ xₖ` to `u • ω (x₁, …, xₖ)`. -/
@[simp]
theorem homEquiv_symm_apply_tmul {k : ℕ} (ω : L [⋀^Fin k]→ₗ[R] M) (u : U) (v : Fin k → L) :
    (homEquiv R L M k).symm ω (u ⊗ₜ exteriorPower.ιMulti R k v) = u • ω v := by
  simp [homEquiv, AlgebraTensorModule.lift.equiv]

/-- **`U(L)`-linear maps out of `U(L) ⊗ ⋀ᵏ L` are determined by their values on the generators**
`1 ⊗ x₁ ∧ ⋯ ∧ xₖ`. -/
@[ext high + 1]
theorem hom_ext {k : ℕ} {f g : U ⊗[R] ⋀[R]^k L →ₗ[U] M}
    (h : ∀ v, f (1 ⊗ₜ exteriorPower.ιMulti R k v) = g (1 ⊗ₜ exteriorPower.ιMulti R k v)) :
    f = g :=
  (homEquiv R L M k).injective <| AlternatingMap.ext fun v ↦ by
    rw [homEquiv_apply, homEquiv_apply, h]

/-- `homEquiv` is natural in the target. -/
theorem homEquiv_comp {M' : Type*} [AddCommGroup M'] [Module R M'] [Module U M']
    [IsScalarTower R U M'] {k : ℕ} (g : M →ₗ[U] M') (f : U ⊗[R] ⋀[R]^k L →ₗ[U] M) :
    homEquiv R L M' k (g ∘ₗ f) =
      (g.restrictScalars R).compAlternatingMap (homEquiv R L M k f) := by
  ext v
  simp

end HomEquiv

/-- The differential `U(L) ⊗ ⋀ᵏ⁺¹ L → U(L) ⊗ ⋀ᵏ L` of the standard complex: the `U(L)`-linear
map that corresponds under `homEquiv` to the Chevalley–Eilenberg differential of the cochain of
generators `standardComplex.ιMulti R L k`, for the action of `L` on `U(L) ⊗ ⋀ᵏ L` by left
multiplication. Its formula is `d_zero_tmul_ιMulti` and `d_succ_tmul_ιMulti`. -/
noncomputable def d (k : ℕ) : U ⊗[R] ⋀[R]^(k + 1) L →ₗ[U] U ⊗[R] ⋀[R]^k L :=
  letI := UniversalEnvelopingAlgebra.asLieRingModule R L (U ⊗[R] ⋀[R]^k L)
  haveI := UniversalEnvelopingAlgebra.asLieModule R L (U ⊗[R] ⋀[R]^k L)
  (homEquiv R L _ (k + 1)).symm (LieModule.Cohomology.d R L _ k (ιMulti R L k))

variable {R L}

/-- **`Hom_U(-, M)` turns the standard complex into the Chevalley–Eilenberg complex.** For a
`U(L)`-module `M` whose `L`-module structure is the action of the canonical generators, the
cochain of `f ∘ d` is the Chevalley–Eilenberg differential of the cochain of `f`. -/
theorem homEquiv_comp_d {M : Type w} [AddCommGroup M] [Module R M] [Module U M]
    [IsScalarTower R U M] [LieRingModule L M] [LieModule R L M]
    (hM : ∀ (x : L) (m : M), _root_.UniversalEnvelopingAlgebra.ι R x • m = ⁅x, m⁆) {k : ℕ}
    (f : U ⊗[R] ⋀[R]^k L →ₗ[U] M) :
    homEquiv R L M (k + 1) (f ∘ₗ d R L k) =
      LieModule.Cohomology.d R L M k (homEquiv R L M k f) := by
  let := UniversalEnvelopingAlgebra.asLieRingModule R L (U ⊗[R] ⋀[R]^k L)
  have := UniversalEnvelopingAlgebra.asLieModule R L (U ⊗[R] ⋀[R]^k L)
  -- `f` intertwines left multiplication by `ι x` on `U ⊗ ⋀ᵏ L` with the bracket on `M`, so the
  -- naturality of the Chevalley–Eilenberg differential applies to `f` and `ιMulti R L k`.
  have h := LieModule.Cohomology.compLinearMap_d_eq_compAlternatingMap_d (LieHom.id : L →ₗ⁅R⁆ L)
    (f := f.restrictScalars R) (ω := homEquiv R L M k f) (ω' := ιMulti R L k)
    (fun y m ↦ by
      simp only [LieHom.id_apply, LinearMap.coe_restrictScalars]
      rw [UniversalEnvelopingAlgebra.asLieRingModule_bracket, map_smul, hM])
    (by ext v; simp)
  rw [homEquiv_comp, d, LinearEquiv.apply_symm_apply]
  ext v
  simpa using congr($h v).symm

variable (R L) in
/-- **The differential of the standard complex squares to zero.** -/
@[simp]
theorem d_comp_d (k : ℕ) : d R L k ∘ₗ d R L (k + 1) = 0 := by
  let := UniversalEnvelopingAlgebra.asLieRingModule R L (U ⊗[R] ⋀[R]^k L)
  have := UniversalEnvelopingAlgebra.asLieModule R L (U ⊗[R] ⋀[R]^k L)
  apply (homEquiv R L _ (k + 2)).injective
  rw [homEquiv_comp_d fun x m ↦ (UniversalEnvelopingAlgebra.asLieRingModule_bracket R L _ x m).symm,
    d, LinearEquiv.apply_symm_apply, LieModule.Cohomology.d_d, map_zero]

/-- The action of `L` on `U(L) ⊗ ⋀ᵏ L` by left multiplication, used to define `d`:
`⁅x, u ⊗ y⁆ = x u ⊗ y`. -/
@[simp]
theorem lie_tmul {k : ℕ} (x : L) (u : U) (y : ⋀[R]^k L) :
    letI := UniversalEnvelopingAlgebra.asLieRingModule R L (U ⊗[R] ⋀[R]^k L)
    ⁅x, u ⊗ₜ[R] y⁆ = (_root_.UniversalEnvelopingAlgebra.ι R x * u) ⊗ₜ y := by
  rw [UniversalEnvelopingAlgebra.asLieRingModule_bracket, smul_tmul', smul_eq_mul]

/-- The differential `U(L) ⊗ L → U(L) ⊗ ⋀⁰ L` in degree one: `d(u ⊗ x) = u x ⊗ 1`. -/
@[simp]
theorem d_zero_tmul_ιMulti (u : U) (v : Fin 1 → L) :
    d R L 0 (u ⊗ₜ exteriorPower.ιMulti R 1 v) =
      (u * _root_.UniversalEnvelopingAlgebra.ι R (v 0)) ⊗ₜ exteriorPower.ιMulti R 0 ![] := by
  simp [d, smul_tmul']

/-- **The formula for the differential of the standard complex** in positive degree:
`d(u ⊗ x₀ ∧ ⋯ ∧ xₖ₊₁) = ∑ i, (-1)^i u xᵢ ⊗ ⋯ x̂ᵢ ⋯ + ∑_{i < j} (-1)^(i + j) u ⊗ ⁅xᵢ, xⱼ⁆ ∧ ⋯`, where
the pairs `i < j` are written as `(i.castSucc, j.succ)` with `i ≤ j`. -/
theorem d_succ_tmul_ιMulti {k : ℕ} (u : U) (v : Fin (k + 2) → L) :
    d R L (k + 1) (u ⊗ₜ exteriorPower.ιMulti R (k + 2) v) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
          (u * _root_.UniversalEnvelopingAlgebra.ι R (v i)) ⊗ₜ
            exteriorPower.ιMulti R (k + 1) (i.removeNth v) +
        ∑ i : Fin (k + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          u ⊗ₜ exteriorPower.ιMulti R (k + 1)
            (Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v))) := by
  simp [d, LieModule.Cohomology.d_succ_apply, Finset.smul_sum, smul_comm u, smul_tmul' (R' := U)]

/-- The differential `U(L) ⊗ ⋀² L → U(L) ⊗ L` in degree two:
`d(u ⊗ x ∧ y) = u x ⊗ y - u y ⊗ x - u ⊗ ⁅x, y⁆`. -/
theorem d_one_tmul_ιMulti (u : U) (x y : L) :
    d R L 1 (u ⊗ₜ exteriorPower.ιMulti R 2 ![x, y]) =
      (u * _root_.UniversalEnvelopingAlgebra.ι R x) ⊗ₜ exteriorPower.ιMulti R 1 ![y] -
        (u * _root_.UniversalEnvelopingAlgebra.ι R y) ⊗ₜ exteriorPower.ιMulti R 1 ![x] -
          u ⊗ₜ exteriorPower.ιMulti R 1 ![⁅x, y⁆] := by
  have h₀ : Fin.removeNth 0 ![x, y] = ![y] := by ext i; fin_cases i; rfl
  have h₁ : Fin.removeNth 1 ![x, y] = ![x] := by ext i; fin_cases i; rfl
  rw [d_succ_tmul_ιMulti]
  simp [Fin.sum_univ_two, h₀, h₁, sub_eq_add_neg]

end standardComplex

/-- **The standard complex** `⋯ → U(L) ⊗ ⋀² L → U(L) ⊗ L → U(L)` of a Lie algebra `L`: the chain
complex of `U(L)`-modules with `U(L) ⊗ ⋀ᵏ L` in degree `k` and the differential
`standardComplex.d`. -/
noncomputable def standardComplex : ChainComplex (ModuleCat.{max u v} U) ℕ :=
  ChainComplex.of (fun k ↦ ModuleCat.of U (U ⊗[R] ⋀[R]^k L))
    (fun k ↦ ModuleCat.ofHom (standardComplex.d R L k)) fun k ↦ by
      rw [← ModuleCat.ofHom_comp, standardComplex.d_comp_d, ModuleCat.ofHom_zero]

/-- The degree `k` term of the standard complex is `U(L) ⊗ ⋀ᵏ L`. -/
@[simp]
theorem standardComplex_X (k : ℕ) :
    (standardComplex R L).X k = ModuleCat.of U (U ⊗[R] ⋀[R]^k L) := by
  rw [standardComplex, ChainComplex.of_X]

open CategoryTheory in
/-- The differential of the standard complex from degree `k + 1` to degree `k` is
`standardComplex.d`, once both terms are identified by `standardComplex_X`. -/
@[simp]
theorem standardComplex_d (k : ℕ) :
    eqToHom (standardComplex_X R L (k + 1)).symm ≫ (standardComplex R L).d (k + 1) k ≫
      eqToHom (standardComplex_X R L k) = ModuleCat.ofHom (standardComplex.d R L k) := by
  unfold standardComplex
  simp

open CategoryTheory in
/-- The standard complex is exact in degree `k + 1` exactly when the differentials
`U(L) ⊗ ⋀ᵏ⁺² L → U(L) ⊗ ⋀ᵏ⁺¹ L → U(L) ⊗ ⋀ᵏ L` are exact. -/
theorem standardComplex_exactAt_succ_iff (k : ℕ) :
    (standardComplex R L).ExactAt (k + 1) ↔
      Function.Exact (standardComplex.d R L (k + 1)) (standardComplex.d R L k) := by
  rw [HomologicalComplex.exactAt_iff' _ (k + 1 + 1) (k + 1) k (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  unfold standardComplex
  simp

namespace standardComplex

/-- The augmentation `U(L) ⊗ ⋀⁰ L → R` of the standard complex, `u ⊗ 1 ↦ ε(u)` for the counit `ε`
of `U(L)`. It is semilinear over the counit, that is, `U(L)`-linear for `R` with scalars restricted
along the counit (`ModuleCat.semilinearMapAddEquiv`): `ε(u • z) = ε(u) ε(z)`. -/
noncomputable def ε : U ⊗[R] ⋀[R]^0 L →ₛₗ[(Bialgebra.counitAlgHom R U : U →+* R)] R :=
  (Bialgebra.counitAlgHom R U : U →+* R).toSemilinearMap ∘ₛₗ
    ((AlgebraTensorModule.congr (LinearEquiv.refl U U) (exteriorPower.zeroEquiv R L)).trans
      (AlgebraTensorModule.rid R U U)).toLinearMap

variable {R L}

/-- The augmentation sends `u ⊗ y` to `ε(u) y`, identifying `⋀⁰ L` with `R`. -/
@[simp]
theorem ε_tmul (u : U) (y : ⋀[R]^0 L) :
    ε R L (u ⊗ₜ y) = Coalgebra.counit (R := R) u * exteriorPower.zeroEquiv R L y := by
  simp [ε, mul_comm]

/-- The augmentation sends `u ⊗ 1` to `ε(u)`. -/
theorem ε_tmul_ιMulti (u : U) (v : Fin 0 → L) :
    ε R L (u ⊗ₜ exteriorPower.ιMulti R 0 v) = Coalgebra.counit (R := R) u := by
  simp

/-- The augmentation vanishes on the image of the differential. -/
@[simp]
theorem ε_d (w : U ⊗[R] ⋀[R]^1 L) : ε R L (d R L 0 w) = 0 := by
  induction w using TensorProduct.inductionOn with
  | tmul u y =>
    obtain ⟨x, rfl⟩ := (exteriorPower.oneEquiv R L).symm.surjective y
    simp [exteriorPower.oneEquiv_symm_apply, Bialgebra.counit_mul]
  | add w w' hw hw' => rw [map_add, map_add, hw, hw', add_zero]

variable (R L)

/-- The augmentation is surjective. -/
theorem ε_surjective : Function.Surjective (ε R L) := fun r ↦
  ⟨algebraMap R U r ⊗ₜ exteriorPower.ιMulti R 0 ![], by simp⟩

/-- **The augmented standard complex is exact in degree zero**: the kernel of the augmentation
`U(L) → R` is the image of `d : U(L) ⊗ L → U(L)`, the left ideal generated by `L`. -/
theorem exact_d_zero_ε : Function.Exact (d R L 0) (ε R L) := by
  -- `U(L) ⊗ ⋀⁰ L` is `U(L)`, with inverse `u ↦ u ⊗ 1`.
  let e : U ⊗[R] ⋀[R]^0 L ≃ₗ[U] U :=
    (AlgebraTensorModule.congr (LinearEquiv.refl U U) (exteriorPower.zeroEquiv R L)).trans
      (AlgebraTensorModule.rid R U U)
  have he (u : U) : e.symm u = u ⊗ₜ exteriorPower.ιMulti R 0 ![] :=
    e.symm_apply_eq.mpr <| by simp [e]
  -- The left ideal generated by `L` is sent into the image of `d`.
  have hle : Ideal.span (Set.range (_root_.UniversalEnvelopingAlgebra.ι R)) ≤
      (LinearMap.range (d R L 0)).comap e.symm.toLinearMap := by
    rw [Ideal.span_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨1 ⊗ₜ exteriorPower.ιMulti R 1 ![x], by simp [he]⟩
  intro z
  obtain ⟨u, rfl⟩ := e.symm.surjective z
  refine ⟨fun hu ↦ ?_, fun ⟨w, hw⟩ ↦ hw ▸ ε_d w⟩
  rw [he, ε_tmul_ιMulti] at hu
  have hu' : u ∈ Ideal.span (Set.range (_root_.UniversalEnvelopingAlgebra.ι R)) := by
    rw [← UniversalEnvelopingAlgebra.augmentation_toIdeal_eq_span_range_ι]
    exact HopfIdeal.mem_toIdeal.mpr ((HopfIdeal.mem_augmentation R U).mpr hu)
  exact hle hu'

end standardComplex

end TauCeti.LieAlgebra
