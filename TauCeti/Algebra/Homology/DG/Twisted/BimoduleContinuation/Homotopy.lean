/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.BimoduleContinuation.Comp

/-!
# Parametrized cocycles through a bimodule

Let `mP` be a twisting cocycle on `(P, ind)` over a differential graded algebra `(𝒜, dA)`, `mQ` a
twisting cocycle on `(Q, indQ)` over `(ℬ, dB)`, and `ν₀`, `ν₁` two continuation cocycles from `mP`
to `mQ` through a DG `(𝒜, ℬ)`-bimodule `N` (`TauCeti.BimoduleContinuationCocycle`). A
**parametrized cocycle through `N`** from `ν₀` to `ν₁` is a matrix `h x y ∈ N` of degree
`indQ y - ind x - 1` with

`dN (h x y) = ν₁ x y - ν₀ x y + Σ_z (-1) ^ (ind x - ind z) • mP x z • h z y
  + Σ_z (-1) ^ (ind x - indQ z) • h x z • mQ z y`,

the parametrized equation of `TauCeti.ParametrizedCocycle` with the products replaced by the two
actions on `N`. For a DG right module `ℳ` over `𝒜` it induces the map

`𝔥 : ℳ ⊗ ⟨P⟩ → (ℳ ⊗_𝒜 N) ⊗ ⟨Q⟩`, `𝔥 (α ⊗ x) = (-1) ^ |α| Σ_y (α ⊗ h x y) ⊗ y`

(`TauCeti.bimoduleHomotopyMap`), which lowers the total degree by one and is a chain homotopy
between the two continuation maps: `Ψ¹ - Ψ⁰ = D_Q ∘ 𝔥 + 𝔥 ∘ D_P`
(`TauCeti.bimoduleHomotopyMap_twistedDifferential`). So the continuation maps of two continuation
cocycles through `N` joined by a parametrized cocycle are homotopic
(`TauCeti.BimoduleParametrizedCocycle.homotopy`), and they induce the same map in cohomology.

Parametrized cocycles through `N` reverse and compose
(`TauCeti.BimoduleParametrizedCocycle.symm`, `TauCeti.BimoduleParametrizedCocycle.trans`), are
pushed along morphisms of DG bimodules (`TauCeti.BimoduleParametrizedCocycle.map`), and are
whiskered by continuation cocycles through a second bimodule on either side, through the tensor
product of the bimodules (`TauCeti.BimoduleParametrizedCocycle.compRight`,
`TauCeti.BimoduleParametrizedCocycle.compLeft`), as continuation cocycles through bimodules compose
(`TauCeti.BimoduleContinuationCocycle.comp`).

For the chains `C_*(Ω_{y₀} Y)` and `C_*(Ω_{y₁} Y)` on the Moore loops at two points of a space and
the chain bimodule `C_*(P_{y₀→y₁} Y)` of the Moore paths between them, continuation cocycles
through the path chains change the basepoint of a DG Morse complex, and parametrized cocycles
through the path chains are the data that make two such changes of basepoint homotopic.

## Main definitions

* `TauCeti.bimoduleHomotopyMap M N h`: the map `ℳ ⊗ ⟨P⟩ → (ℳ ⊗_𝒜 N) ⊗ ⟨Q⟩` of a matrix
  `h : P → Q → N`, with the Koszul sign.
* `TauCeti.BimoduleParametrizedCocycle ν₀ ν₁`: parametrized cocycles through `N` between
  continuation cocycles through `N`.
* `TauCeti.BimoduleParametrizedCocycle.homotopy`: the homotopy between the continuation morphisms
  of `ν₁` and `ν₀`.
* `TauCeti.BimoduleParametrizedCocycle.ofEq`, `TauCeti.BimoduleParametrizedCocycle.symm`,
  `TauCeti.BimoduleParametrizedCocycle.trans`: the zero, reversed and composed parametrized
  cocycles.
* `TauCeti.BimoduleParametrizedCocycle.map`: the parametrized cocycle pushed along a morphism of DG
  bimodules.
* `TauCeti.BimoduleParametrizedCocycle.compRight`, `TauCeti.BimoduleParametrizedCocycle.compLeft`:
  the parametrized cocycle whiskered by a continuation cocycle through another bimodule.

## Main results

* `TauCeti.bimoduleHomotopyMap_mem_twistedTotalGrading`: the homotopy map lowers the total degree
  by one.
* `TauCeti.bimoduleHomotopyMap_twistedDifferential`: the chain homotopy identity
  `Ψ¹ - Ψ⁰ = D_Q ∘ 𝔥 + 𝔥 ∘ D_P`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3, 4 and 6.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4, Definitions 1.10 and 1.11.
-/

public section

open CategoryTheory MulOpposite

namespace TauCeti

open BalancedTensorProduct DGRightModuleCat

universe uR uA uB uC uD uM uN uP

variable {R : Type uR} {A : Type uA} {B : Type uB}
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
  {P : Type uP} {Q : Type uP} {ind : P → ℤ} {indQ : Q → ℤ} [Fintype P]

/-! ### The homotopy map of a matrix with entries in a bimodule -/

section Map

variable {M : DGRightModuleCat.{uR, uA, uM} hA} (N : DGBimoduleCat.{uR, uA, uB, uN} hA hB)

variable (M) in
/-- The map `ℳ ⊗ ⟨P⟩ → (ℳ ⊗_𝒜 N) ⊗ ⟨Q⟩` of a matrix `h : P → Q → N` with the Koszul sign, on the
models `P → ℳ` and `Q → ℳ ⊗_𝒜 N`: its `y`-component is `(𝔥 f) y = Σ_x ε (f x) ⊗ h x y`, where `ε` is
the Koszul twist of parameter one, so that on a homogeneous elementary tensor
`𝔥 (α ⊗ x) = (-1) ^ |α| Σ_y (α ⊗ h x y) ⊗ y` (`TauCeti.bimoduleHomotopyMap_single_apply`). -/
noncomputable def bimoduleHomotopyMap (h : P → Q → N) :
    (P → M) →ₗ[R] (Q → tensorBimoduleObj M N) where
  toFun f y := ∑ x, tmul R A ((InternalGrading.ofDecomposition M.grading).koszulTwist 1 (f x))
    (h x y)
  map_add' f g := by
    funext y
    simp only [Pi.add_apply, map_add, add_tmul, Finset.sum_add_distrib]
  map_smul' r f := by
    funext y
    simp only [Pi.smul_apply, map_smul, smul_tmul, RingHom.id_apply, Finset.smul_sum]

variable {N} (h : P → Q → N)

theorem bimoduleHomotopyMap_apply (f : P → M) (y : Q) :
    bimoduleHomotopyMap M N h f y =
      ∑ x, tmul R A ((InternalGrading.ofDecomposition M.grading).koszulTwist 1 (f x)) (h x y) :=
  (rfl)

/-- The `y`-component of the homotopy map of a homogeneous elementary tensor `α ⊗ x`, with `α` of
degree `q`, is `(-1) ^ q (α ⊗ h x y)`. -/
theorem bimoduleHomotopyMap_single_apply [DecidableEq P] (x : P) {q : ℤ} {α : M}
    (hα : α ∈ M.grading q) (y : Q) :
    bimoduleHomotopyMap M N h (Pi.single x α) y = q.negOnePow • tmul R A α (h x y) := by
  rw [bimoduleHomotopyMap_apply, Finset.sum_eq_single x (fun x' _ hx' ↦ by simp [hx'])
    (by simp), Pi.single_eq_same, koszulTwist_one_eq_negOnePow_smul (R := R) hα,
    negOnePow_smul_eq_negOnePowCast_smul (R := R), negOnePow_smul_eq_negOnePowCast_smul (R := R),
    smul_tmul]

/-- The homotopy map of a matrix with homogeneous entries of degree `indQ y - ind x - 1` lowers
the total degree by one. -/
theorem bimoduleHomotopyMap_mem_twistedTotalGrading
    (hh : ∀ x y, h x y ∈ N.grading (indQ y - ind x - 1)) {n : ℤ} {f : P → M}
    (hf : f ∈ twistedTotalGrading M.grading ind n) :
    bimoduleHomotopyMap M N h f ∈
      twistedTotalGrading (tensorBimoduleObj M N).grading indQ (n - 1) := by
  rw [mem_twistedTotalGrading_iff] at hf ⊢
  intro y
  rw [bimoduleHomotopyMap_apply]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  rw [koszulTwist_one_eq_negOnePow_smul (R := R) (hf x),
    negOnePow_smul_eq_negOnePowCast_smul (R := R), smul_tmul]
  refine Submodule.smul_mem _ _ ?_
  have := tmul_mem_tensorBimoduleObj_grading (hf x) (hh x y)
  convert this using 2
  ring

variable [Fintype Q]

/-- The chain homotopy identity of `TauCeti.bimoduleHomotopyMap` on a homogeneous elementary
tensor `α ⊗ x`. -/
private theorem bimoduleHomotopyMap_twistedDifferential_single [DecidableEq P]
    (mP : P → P → A) (mQ : Q → Q → B) (ν₀ ν₁ : P → Q → N)
    (hh : ∀ x y, h x y ∈ N.grading (indQ y - ind x - 1))
    (hm : ∀ x y, mP x y ∈ 𝒜 (ind y - ind x + 1))
    (hp : ∀ x y, N.differential (h x y) = ν₁ x y - ν₀ x y +
      ∑ z, (ind x - ind z).negOnePow • (mP x z • h z y) +
      ∑ z, (ind x - indQ z).negOnePow • (op (mQ z y) • h x z))
    (x : P) {q : ℤ} {α : M} (hα : α ∈ M.grading q) :
    bimoduleContinuationMap M N ν₁ (Pi.single x α) -
        bimoduleContinuationMap M N ν₀ (Pi.single x α) =
      twistedDifferential mQ (tensorBimoduleObj M N).grading (tensorBimoduleObj M N).differential
          (bimoduleHomotopyMap M N h (Pi.single x α)) +
        bimoduleHomotopyMap M N h (twistedDifferential mP M.grading M.differential
          (Pi.single x α)) := by
  funext w
  -- `D_Q ∘ 𝔥`, through the Leibniz rule of the tensor product.
  have hR₁ : twistedDifferential mQ (tensorBimoduleObj M N).grading
      (tensorBimoduleObj M N).differential (bimoduleHomotopyMap M N h (Pi.single x α)) w =
        q.negOnePow • tmul R A (M.differential α) (h x w) + tmul R A α (N.differential (h x w)) -
          ∑ y, (ind x - indQ y).negOnePow • tmul R A α (op (mQ y w) • h x y) := by
    rw [twistedDifferential_apply]
    simp only [bimoduleHomotopyMap_single_apply h x hα]
    rw [map_zsmul_unit, tensorBimoduleObj_differential_tmul hα, smul_add, smul_smul,
      Int.units_mul_self, one_smul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hmem : q.negOnePow • tmul R A α (h x y) ∈
        (tensorBimoduleObj M N).grading (q + (indQ y - ind x - 1)) :=
      Submodule.smul_of_tower_mem _ _ (tmul_mem_tensorBimoduleObj_grading hα (hh x y))
    rw [koszulTwist_one_eq_negOnePow_smul (R := R) hmem, ← smul_tmul_right, smul_smul,
      smul_comm (op (mQ y w)), ← Units.neg_smul]
    congr 1
    rw [negOnePow_mul_negOnePow_of_even (c := (ind x - indQ y) + 1)
      ⟨q + indQ y - ind x - 1, by ring⟩,
      Int.negOnePow_succ]
  -- `𝔥 ∘ D_P`, with the left action balanced across the tensor.
  have hR₂ : bimoduleHomotopyMap M N h (twistedDifferential mP M.grading M.differential
      (Pi.single x α)) w =
        -(q.negOnePow • tmul R A (M.differential α) (h x w)) -
          ∑ z, (ind x - ind z).negOnePow • tmul R A α (mP x z • h z w) := by
    rw [twistedDifferential_single mP M.differential x hα, map_add, map_sum, Pi.add_apply,
      Finset.sum_apply,
      bimoduleHomotopyMap_single_apply h x (M.isDGRightModule.isHomogeneous.map_mem hα) w,
      Int.negOnePow_succ, Units.neg_smul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hmem : q.negOnePow • (op (mP x z) • α) ∈ M.grading (q + (ind z - ind x + 1)) :=
      Submodule.smul_of_tower_mem _ _ (op_smul_mem_of_mem_graded (hm x z) hα)
    rw [bimoduleHomotopyMap_single_apply h z hmem w, units_smul_tmul, balance, smul_smul,
      ← Units.neg_smul]
    congr 1
    rw [negOnePow_mul_negOnePow_of_even (c := (ind x - ind z) + 1) ⟨q + ind z - ind x, by ring⟩,
      Int.negOnePow_succ]
  rw [Pi.add_apply, hR₁, hR₂, hp x w, tmul_add, tmul_add, tmul_sub, tmul_sum, tmul_sum]
  simp only [Pi.sub_apply, bimoduleContinuationMap_single_apply, tmul_units_smul]
  abel

/-- **The chain homotopy identity**: for a matrix `h` with homogeneous entries of degree
`indQ y - ind x - 1` which satisfies the parametrized equation through `N` between the matrices
`ν₀` and `ν₁`, the homotopy map `𝔥 : ℳ ⊗ ⟨P⟩ → (ℳ ⊗_𝒜 N) ⊗ ⟨Q⟩` satisfies
`Ψ¹ - Ψ⁰ = D_Q ∘ 𝔥 + 𝔥 ∘ D_P`. -/
theorem bimoduleHomotopyMap_twistedDifferential (mP : P → P → A) (mQ : Q → Q → B)
    (ν₀ ν₁ : P → Q → N) (hh : ∀ x y, h x y ∈ N.grading (indQ y - ind x - 1))
    (hm : ∀ x y, mP x y ∈ 𝒜 (ind y - ind x + 1))
    (hp : ∀ x y, N.differential (h x y) = ν₁ x y - ν₀ x y +
      ∑ z, (ind x - ind z).negOnePow • (mP x z • h z y) +
      ∑ z, (ind x - indQ z).negOnePow • (op (mQ z y) • h x z))
    (f : P → M) :
    bimoduleContinuationMap M N ν₁ f - bimoduleContinuationMap M N ν₀ f =
      twistedDifferential mQ (tensorBimoduleObj M N).grading (tensorBimoduleObj M N).differential
          (bimoduleHomotopyMap M N h f) +
        bimoduleHomotopyMap M N h (twistedDifferential mP M.grading M.differential f) := by
  classical
  -- Reduce to a homogeneous elementary tensor `α ⊗ x`.
  have hlin : bimoduleContinuationMap M N ν₁ - bimoduleContinuationMap M N ν₀ =
      twistedDifferential mQ (tensorBimoduleObj M N).grading
          (tensorBimoduleObj M N).differential ∘ₗ bimoduleHomotopyMap M N h +
        bimoduleHomotopyMap M N h ∘ₗ twistedDifferential mP M.grading M.differential :=
    LinearMap.pi_ext_of_decomposition M.grading fun x q α hα ↦ by
      simpa using bimoduleHomotopyMap_twistedDifferential_single h mP mQ ν₀ ν₁ hh hm hp x hα
  simpa using LinearMap.congr_fun hlin f

end Map

/-! ### Parametrized cocycles through a bimodule -/

variable [Fintype Q]

/-- A **parametrized cocycle through the DG bimodule `N`** between two continuation cocycles `ν₀`
and `ν₁` through `N` from `mP` to `mQ`: a matrix `h x y ∈ N` of degree `indQ y - ind x - 1` with
`dN (h x y) = ν₁ x y - ν₀ x y + Σ_z (-1) ^ (ind x - ind z) • mP x z • h z y
  + Σ_z (-1) ^ (ind x - indQ z) • h x z • mQ z y`. -/
structure BimoduleParametrizedCocycle {mP : TwistingCocycle 𝒜 dA P ind}
    {mQ : TwistingCocycle ℬ dB Q indQ} {N : DGBimoduleCat.{uR, uA, uB, uN} hA hB}
    (ν₀ ν₁ : BimoduleContinuationCocycle mP mQ N) where
  /-- The entries of the parametrized cocycle. -/
  h : P → Q → N
  /-- The entry `h x y` has cohomological degree `indQ y - ind x - 1`. -/
  mem_graded : ∀ x y, h x y ∈ N.grading (indQ y - ind x - 1)
  /-- The parametrized equation. -/
  parametrized : ∀ x y, N.differential (h x y) = ν₁.ν x y - ν₀.ν x y +
    ∑ z, (ind x - ind z).negOnePow • (mP.m x z • h z y) +
    ∑ z, (ind x - indQ z).negOnePow • (op (mQ.m z y) • h x z)

namespace BimoduleParametrizedCocycle

section Basic

variable {mP : TwistingCocycle 𝒜 dA P ind} {mQ : TwistingCocycle ℬ dB Q indQ}
  {N N' N'' : DGBimoduleCat.{uR, uA, uB, uN} hA hB}
  {ν₀ ν₁ ν₂ : BimoduleContinuationCocycle mP mQ N}

@[ext]
theorem ext {η₁ η₂ : BimoduleParametrizedCocycle ν₀ ν₁} (h : ∀ x y, η₁.h x y = η₂.h x y) :
    η₁ = η₂ := by
  obtain ⟨h₁, _, _⟩ := η₁
  obtain ⟨h₂, _, _⟩ := η₂
  obtain rfl : h₁ = h₂ := funext fun x ↦ funext fun y ↦ h x y
  rfl

/-- The zero matrix is a parametrized cocycle through `N` between equal continuation cocycles. -/
def ofEq (hν : ν₀ = ν₁) : BimoduleParametrizedCocycle ν₀ ν₁ where
  h := 0
  mem_graded _ _ := zero_mem _
  parametrized x y := by
    subst hν
    simp

@[simp]
theorem ofEq_h (hν : ν₀ = ν₁) : (ofEq hν).h = 0 :=
  (rfl)

/-- **Parametrized cocycles through `N` reverse**: the negative of a parametrized cocycle from `ν₀`
to `ν₁` is a parametrized cocycle from `ν₁` to `ν₀`. -/
def symm (η : BimoduleParametrizedCocycle ν₀ ν₁) : BimoduleParametrizedCocycle ν₁ ν₀ where
  h := -η.h
  mem_graded x y := neg_mem (η.mem_graded x y)
  parametrized x y := by
    simp only [Pi.neg_apply, map_neg, η.parametrized x y, smul_neg, Finset.sum_neg_distrib]
    abel

@[simp]
theorem symm_h (η : BimoduleParametrizedCocycle ν₀ ν₁) : η.symm.h = -η.h :=
  (rfl)

/-- **Parametrized cocycles through `N` compose**: the sum of parametrized cocycles from `ν₀` to
`ν₁` and from `ν₁` to `ν₂` is a parametrized cocycle from `ν₀` to `ν₂`. -/
def trans (η₁ : BimoduleParametrizedCocycle ν₀ ν₁) (η₂ : BimoduleParametrizedCocycle ν₁ ν₂) :
    BimoduleParametrizedCocycle ν₀ ν₂ where
  h := η₁.h + η₂.h
  mem_graded x y := add_mem (η₁.mem_graded x y) (η₂.mem_graded x y)
  parametrized x y := by
    simp only [Pi.add_apply, map_add, η₁.parametrized x y, η₂.parametrized x y, smul_add,
      Finset.sum_add_distrib]
    abel

@[simp]
theorem trans_h (η₁ : BimoduleParametrizedCocycle ν₀ ν₁) (η₂ : BimoduleParametrizedCocycle ν₁ ν₂) :
    (η₁.trans η₂).h = η₁.h + η₂.h :=
  (rfl)

/-- The parametrized cocycle through `N'` between `ν₀.map g` and `ν₁.map g` obtained from a
parametrized cocycle through `N` by applying a morphism of DG bimodules `g : N ⟶ N'` to its
entries. -/
def map (η : BimoduleParametrizedCocycle ν₀ ν₁) (g : N ⟶ N') :
    BimoduleParametrizedCocycle (ν₀.map g) (ν₁.map g) where
  h x y := g (η.h x y)
  mem_graded x y := GradedFunLike.map_mem g (η.mem_graded x y)
  parametrized x y := by
    rw [DGBimoduleCat.map_d, η.parametrized, map_add, map_add, map_sub, map_sum, map_sum]
    simp only [BimoduleContinuationCocycle.map_ν, DGBimoduleCat.map_smul_left, map_zsmul_unit,
      map_smul]

@[simp]
theorem map_h (η : BimoduleParametrizedCocycle ν₀ ν₁) (g : N ⟶ N') (x : P) (y : Q) :
    (η.map g).h x y = g (η.h x y) :=
  (rfl)

end Basic

/-! ### The homotopy of a parametrized cocycle -/

section Homotopy

variable {mP : TwistingCocycle 𝒜 dA P ind} {mQ : TwistingCocycle ℬ dB Q indQ}
  {N : DGBimoduleCat.{uR, uA, uB, uN} hA hB} {ν₀ ν₁ : BimoduleContinuationCocycle mP mQ N}
  (M : DGRightModuleCat.{uR, uA, max uM uN} hA)

/-- A parametrized cocycle `η` through `N` between continuation cocycles `ν₀` and `ν₁` is a
homotopy between their continuation morphisms, from the twisted complex of `ℳ` over `mP` to the
twisted complex of `ℳ ⊗_𝒜 N` over `mQ`, whose component `X i ⟶ X (i - 1)` is the homotopy map. -/
noncomputable def homotopy (η : BimoduleParametrizedCocycle ν₀ ν₁) :
    Homotopy (ν₁.continuationHom M) (ν₀.continuationHom M) where
  hom i j :=
    if hij : j + 1 = i then
      ModuleCat.ofHom
        ((twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting
            (tensorBimoduleObj M N).isDGRightModule j).symm.toLinearMap ∘ₗ
          (bimoduleHomotopyMap M N η.h).restrict (fun _ hf ↦ by
            have := bimoduleHomotopyMap_mem_twistedTotalGrading η.h η.mem_graded hf
            rwa [show i - 1 = j by omega] at this) ∘ₗ
          (twistedCochainComplexXEquiv mP.mem_graded mP.twisting M.isDGRightModule i).toLinearMap)
    else 0
  zero i j hij := by
    have hij' : ¬ j + 1 = i := by simpa using hij
    simp only [hij', dite_false]
  comm i := by
    -- Write `i = n + 1`, so that both differentials are in the form `d n (n + 1)`.
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    have hnext : (ComplexShape.up ℤ).Rel (n + 1) (n + 1 + 1) := rfl
    have hprev : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
    rw [dNext_eq _ hnext, prevD_eq _ hprev]
    simp only [dite_true]
    refine ModuleCat.hom_ext (LinearMap.ext fun f ↦ ?_)
    refine (twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting
      (tensorBimoduleObj M N).isDGRightModule (n + 1)).injective (Subtype.ext ?_)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_add, LinearMap.add_apply,
      map_add, Submodule.coe_add, ModuleCat.hom_ofHom, twistedCochainComplexXEquiv_d,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, LinearMap.restrict_apply]
    rw [BimoduleContinuationCocycle.continuationHom_f_apply,
      BimoduleContinuationCocycle.continuationHom_f_apply]
    exact (sub_eq_iff_eq_add.mp (bimoduleHomotopyMap_twistedDifferential η.h mP.m mQ.m ν₀.ν ν₁.ν
      η.mem_graded mP.mem_graded η.parametrized _)).trans (by abel)

/-- The component `X (j + 1) ⟶ X j` of the homotopy of a parametrized cocycle through `N` is its
homotopy map. -/
@[simp]
theorem homotopy_hom_apply (η : BimoduleParametrizedCocycle ν₀ ν₁) (j : ℤ)
    (f : (mP.twistedCochainComplex M.differential M.isDGRightModule).X (j + 1)) :
    (twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting (tensorBimoduleObj M N).isDGRightModule j
        (((η.homotopy M).hom (j + 1) j).hom f) : Q → tensorBimoduleObj M N) =
      bimoduleHomotopyMap M N η.h
        (twistedCochainComplexXEquiv mP.mem_graded mP.twisting M.isDGRightModule (j + 1) f) := by
  simp [homotopy]

/-- The components of the homotopy of a parametrized cocycle through `N` vanish outside adjacent
degrees. -/
theorem homotopy_hom_eq_zero (η : BimoduleParametrizedCocycle ν₀ ν₁) {i j : ℤ} (hij : j + 1 ≠ i) :
    (η.homotopy M).hom i j = 0 := by
  simp only [homotopy, hij, dite_false]

end Homotopy

/-! ### Whiskering by continuation cocycles through a second bimodule -/

section Comp

variable {C : Type uC} [Ring C] [Algebra R C] {𝒞 : ℤ → Submodule R C} [GradedAlgebra 𝒞]
  {dC : C →ₗ[R] C} {hC : IsDGAlgebra 𝒞 dC} {S : Type uP} {indS : S → ℤ} [Fintype S]
  {mP : TwistingCocycle 𝒜 dA P ind} {mQ : TwistingCocycle ℬ dB Q indQ}
  {mS : TwistingCocycle 𝒞 dC S indS}
  {N₁ : DGBimoduleCat.{uR, uA, uB, uN} hA hB} {N₂ : DGBimoduleCat.{uR, uB, uC, uN} hB hC}

-- The outer actions on the balanced tensor product, as in `TauCeti.DGBimoduleCat.tensorObj`.
attribute [local instance 100] leftModule rightModule leftIsScalarTower rightIsScalarTower
  outerSMulCommClass

/-- The Leibniz rule on the term `η x z ⊗ μ z y`, with the equations of `η` and `μ` substituted. -/
private theorem differential_tmul_h_ν {ν₀ ν₁ : BimoduleContinuationCocycle mP mQ N₁}
    (η : BimoduleParametrizedCocycle ν₀ ν₁) (μ : BimoduleContinuationCocycle mQ mS N₂) (x : P)
    (z : Q) (y : S) :
    (DGBimoduleCat.tensorObj N₁ N₂).differential
      (tmul R B (η.h x z) (μ.ν z y) : DGBimoduleCat.tensorObj N₁ N₂) =
        (tmul R B (ν₁.ν x z) (μ.ν z y) - tmul R B (ν₀.ν x z) (μ.ν z y) +
          ∑ w, (ind x - ind w).negOnePow • mP.m x w •
            (tmul R B (η.h w z) (μ.ν z y) : DGBimoduleCat.tensorObj N₁ N₂) +
          ∑ w, (ind x - indQ w).negOnePow •
            (tmul R B (η.h x w) (mQ.m w z • μ.ν z y) : DGBimoduleCat.tensorObj N₁ N₂)) +
        (∑ w, (indQ z - ind x - 1).negOnePow •
            (tmul R B (η.h x z) (mQ.m z w • μ.ν w y) : DGBimoduleCat.tensorObj N₁ N₂) +
          ∑ w, (ind x - indS w).negOnePow • (op (mS.m w y) •
            (tmul R B (η.h x z) (μ.ν z w) : DGBimoduleCat.tensorObj N₁ N₂))) := by
  rw [DGBimoduleCat.tensorObj_differential_tmul (η.mem_graded x z), η.parametrized,
    μ.continuation, add_tmul, add_tmul, sub_tmul, tmul_add, smul_add, sum_tmul, sum_tmul,
    tmul_sum, tmul_sum, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · congr 1
    · congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [units_smul_tmul, smul_tmul_left]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [units_smul_tmul, balance]
  · congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [tmul_units_smul, smul_smul, negOnePow_mul_negOnePow_of_even
      (c := ind x - indS w) ⟨indQ z - ind x - 1, by ring⟩, ← smul_tmul_right]

/-- The parametrized equation of the matrix `Σ_z η x z ⊗ μ z y`. The two sums in which `mQ` acts,
on the right of `η` and on the left of `μ`, cancel across the balanced tensor product. -/
private theorem parametrized_compRight {ν₀ ν₁ : BimoduleContinuationCocycle mP mQ N₁}
    (η : BimoduleParametrizedCocycle ν₀ ν₁) (μ : BimoduleContinuationCocycle mQ mS N₂) (x : P)
    (y : S) :
    (DGBimoduleCat.tensorObj N₁ N₂).differential
        (∑ z, tmul R B (η.h x z) (μ.ν z y) : DGBimoduleCat.tensorObj N₁ N₂) =
      (ν₁.comp μ).ν x y - (ν₀.comp μ).ν x y +
        ∑ w, (ind x - ind w).negOnePow • (mP.m x w •
          (∑ z, tmul R B (η.h w z) (μ.ν z y) : DGBimoduleCat.tensorObj N₁ N₂)) +
        ∑ w, (ind x - indS w).negOnePow • (op (mS.m w y) •
          (∑ z, tmul R B (η.h x z) (μ.ν z w) : DGBimoduleCat.tensorObj N₁ N₂)) := by
  rw [map_sum, Finset.sum_congr rfl fun z _ ↦ differential_tmul_h_ν η μ x z y]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  -- The two sums in which `mQ` acts cancel, since `(-1) ^ (ind x - indQ w)` and
  -- `(-1) ^ (indQ w - ind x - 1)` are opposite.
  have hQ : ∑ z, ∑ w, (ind x - indQ w).negOnePow •
        (tmul R B (η.h x w) (mQ.m w z • μ.ν z y) : DGBimoduleCat.tensorObj N₁ N₂) +
      ∑ z, ∑ w, (indQ z - ind x - 1).negOnePow •
        (tmul R B (η.h x z) (mQ.m z w • μ.ν w y) : DGBimoduleCat.tensorObj N₁ N₂) = 0 := by
    rw [Finset.sum_comm (f := fun z w ↦ (indQ z - ind x - 1).negOnePow • _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [Int.negOnePow_eq_neg_of_odd_sub (a := ind x - indQ w) (b := indQ w - ind x - 1)
      ⟨ind x - indQ w, by ring⟩, Units.neg_smul, neg_add_cancel]
  have hcomm (a b c e f : DGBimoduleCat.tensorObj N₁ N₂) :
      a + b + c + (e + f) = a + b + f + (c + e) := by
    abel
  rw [hcomm, hQ, add_zero, Finset.sum_comm (f := fun z w ↦ (ind x - ind w).negOnePow • _),
    Finset.sum_comm (f := fun z w ↦ (ind x - indS w).negOnePow • _),
    BimoduleContinuationCocycle.comp_ν, BimoduleContinuationCocycle.comp_ν]
  simp only [← Finset.smul_sum]

/-- **Whiskering a parametrized cocycle on the right**: from a parametrized cocycle `η` through
`N₁` between continuation cocycles `ν₀` and `ν₁` from `mP` to `mQ`, and a continuation cocycle `μ`
from `mQ` to `mS` through `N₂`, the parametrized cocycle through `N₁ ⊗_ℬ N₂` between `ν₀.comp μ`
and `ν₁.comp μ` with entries `Σ_z η x z ⊗ μ z y`. -/
def compRight {ν₀ ν₁ : BimoduleContinuationCocycle mP mQ N₁}
    (η : BimoduleParametrizedCocycle ν₀ ν₁) (μ : BimoduleContinuationCocycle mQ mS N₂) :
    BimoduleParametrizedCocycle (ν₀.comp μ) (ν₁.comp μ) where
  h x y := ∑ z, tmul R B (η.h x z) (μ.ν z y)
  mem_graded x y := Submodule.sum_mem _ fun z _ ↦ by
    convert DGBimoduleCat.tmul_mem_tensorObj_grading (η.mem_graded x z) (μ.mem_graded z y)
      using 2
    ring
  parametrized := parametrized_compRight η μ

@[simp]
theorem compRight_h {ν₀ ν₁ : BimoduleContinuationCocycle mP mQ N₁}
    (η : BimoduleParametrizedCocycle ν₀ ν₁) (μ : BimoduleContinuationCocycle mQ mS N₂) (x : P)
    (y : S) :
    (η.compRight μ).h x y = ∑ z, tmul R B (η.h x z) (μ.ν z y) :=
  (rfl)

/-- The Leibniz rule on the term `(-1) ^ (indQ z - ind x) μ x z ⊗ η z y`, with the equations of `μ`
and `η` substituted. -/
private theorem differential_tmul_ν_h {ν₀ ν₁ : BimoduleContinuationCocycle mQ mS N₂}
    (μ : BimoduleContinuationCocycle mP mQ N₁) (η : BimoduleParametrizedCocycle ν₀ ν₁) (x : P)
    (z : Q) (y : S) :
    (DGBimoduleCat.tensorObj N₁ N₂).differential
      ((indQ z - ind x).negOnePow •
        tmul R B (μ.ν x z) (η.h z y) : DGBimoduleCat.tensorObj N₁ N₂) =
        (∑ w, (ind x - ind w).negOnePow • mP.m x w • ((indQ z - ind w).negOnePow •
            tmul R B (μ.ν w z) (η.h z y) : DGBimoduleCat.tensorObj N₁ N₂) +
          ∑ w, (indQ z - indQ w - 1).negOnePow •
            (tmul R B (μ.ν x w) (mQ.m w z • η.h z y) : DGBimoduleCat.tensorObj N₁ N₂)) +
        (tmul R B (μ.ν x z) (ν₁.ν z y) - tmul R B (μ.ν x z) (ν₀.ν z y) +
          ∑ w, (indQ z - indQ w).negOnePow •
            (tmul R B (μ.ν x z) (mQ.m z w • η.h w y) : DGBimoduleCat.tensorObj N₁ N₂) +
          ∑ w, (ind x - indS w).negOnePow • (op (mS.m w y) • ((indQ z - ind x).negOnePow •
            tmul R B (μ.ν x z) (η.h z w) : DGBimoduleCat.tensorObj N₁ N₂))) := by
  rw [map_zsmul_unit, DGBimoduleCat.tensorObj_differential_tmul (μ.mem_graded x z),
    μ.continuation, η.parametrized, smul_add, smul_smul, Int.units_mul_self, one_smul,
    add_tmul, sum_tmul, sum_tmul, tmul_add, tmul_add, tmul_sub, tmul_sum, tmul_sum, smul_add,
    Finset.smul_sum, Finset.smul_sum]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← smul_tmul_left, smul_comm (mP.m x w) (indQ z - ind w).negOnePow, smul_smul,
        negOnePow_mul_negOnePow_of_even (c := indQ z - ind x) ⟨ind x - ind w, by ring⟩]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [units_smul_tmul, balance, smul_smul, negOnePow_mul_negOnePow_of_even
        (c := indQ z - indQ w - 1) ⟨0, by ring⟩]
  · congr 1
    · congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [tmul_units_smul]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [tmul_units_smul, ← smul_tmul_right, smul_comm (op (mS.m w y)), smul_smul,
        negOnePow_mul_negOnePow_of_even (c := indQ z - indS w) ⟨0, by ring⟩]

/-- The parametrized equation of the matrix `Σ_z (-1) ^ (indQ z - ind x) μ x z ⊗ η z y`. The two
sums in which `mQ` acts, on the right of `μ` and on the left of `η`, cancel across the balanced
tensor product. -/
private theorem parametrized_compLeft {ν₀ ν₁ : BimoduleContinuationCocycle mQ mS N₂}
    (μ : BimoduleContinuationCocycle mP mQ N₁) (η : BimoduleParametrizedCocycle ν₀ ν₁) (x : P)
    (y : S) :
    (DGBimoduleCat.tensorObj N₁ N₂).differential
        (∑ z, (indQ z - ind x).negOnePow •
          tmul R B (μ.ν x z) (η.h z y) : DGBimoduleCat.tensorObj N₁ N₂) =
      (μ.comp ν₁).ν x y - (μ.comp ν₀).ν x y +
        ∑ w, (ind x - ind w).negOnePow • (mP.m x w •
          (∑ z, (indQ z - ind w).negOnePow •
            tmul R B (μ.ν w z) (η.h z y) : DGBimoduleCat.tensorObj N₁ N₂)) +
        ∑ w, (ind x - indS w).negOnePow • (op (mS.m w y) •
          (∑ z, (indQ z - ind x).negOnePow •
            tmul R B (μ.ν x z) (η.h z w) : DGBimoduleCat.tensorObj N₁ N₂)) := by
  rw [map_sum, Finset.sum_congr rfl fun z _ ↦ differential_tmul_ν_h μ η x z y]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  -- The two sums in which `mQ` acts cancel, since `(-1) ^ (indQ z - indQ w - 1)` and
  -- `(-1) ^ (indQ w - indQ z)` are opposite.
  have hQ : ∑ z, ∑ w, (indQ z - indQ w - 1).negOnePow •
        (tmul R B (μ.ν x w) (mQ.m w z • η.h z y) : DGBimoduleCat.tensorObj N₁ N₂) +
      ∑ z, ∑ w, (indQ z - indQ w).negOnePow •
        (tmul R B (μ.ν x z) (mQ.m z w • η.h w y) : DGBimoduleCat.tensorObj N₁ N₂) = 0 := by
    rw [Finset.sum_comm (f := fun z w ↦ (indQ z - indQ w).negOnePow • _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [Int.negOnePow_eq_neg_of_odd_sub (a := indQ z - indQ w - 1) (b := indQ w - indQ z)
      ⟨indQ z - indQ w - 1, by ring⟩, Units.neg_smul, neg_add_cancel]
  have hcomm (a b c e f g : DGBimoduleCat.tensorObj N₁ N₂) :
      a + b + (c - e + f + g) = c - e + a + g + (b + f) := by
    abel
  rw [hcomm, hQ, add_zero, Finset.sum_comm (f := fun z w ↦ (ind x - ind w).negOnePow • _),
    Finset.sum_comm (f := fun z w ↦ (ind x - indS w).negOnePow • _),
    BimoduleContinuationCocycle.comp_ν, BimoduleContinuationCocycle.comp_ν]
  simp only [← Finset.smul_sum]

/-- **Whiskering a parametrized cocycle on the left**: from a continuation cocycle `μ` from `mP` to
`mQ` through `N₁` and a parametrized cocycle `η` through `N₂` between continuation cocycles `ν₀` and
`ν₁` from `mQ` to `mS`, the parametrized cocycle through `N₁ ⊗_ℬ N₂` between `μ.comp ν₀` and
`μ.comp ν₁` with entries `Σ_z (-1) ^ (indQ z - ind x) μ x z ⊗ η z y`, the sign twist of `μ` against
`η`. -/
def compLeft {ν₀ ν₁ : BimoduleContinuationCocycle mQ mS N₂}
    (η : BimoduleParametrizedCocycle ν₀ ν₁) (μ : BimoduleContinuationCocycle mP mQ N₁) :
    BimoduleParametrizedCocycle (μ.comp ν₀) (μ.comp ν₁) where
  h x y := ∑ z, (indQ z - ind x).negOnePow • tmul R B (μ.ν x z) (η.h z y)
  mem_graded x y := Submodule.sum_mem _ fun z _ ↦ by
    refine Submodule.smul_of_tower_mem _ _ ?_
    convert DGBimoduleCat.tmul_mem_tensorObj_grading (μ.mem_graded x z) (η.mem_graded z y)
      using 2
    ring
  parametrized := parametrized_compLeft μ η

@[simp]
theorem compLeft_h {ν₀ ν₁ : BimoduleContinuationCocycle mQ mS N₂}
    (η : BimoduleParametrizedCocycle ν₀ ν₁) (μ : BimoduleContinuationCocycle mP mQ N₁) (x : P)
    (y : S) :
    (η.compLeft μ).h x y = ∑ z, (indQ z - ind x).negOnePow • tmul R B (μ.ν x z) (η.h z y) :=
  (rfl)

end Comp

end BimoduleParametrizedCocycle

end TauCeti
