/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Lifting

/-!
# Continuation cocycles lifting maps up to homotopy

Let `mP` and `mQ` be row-finite twisting cocycles over a DG algebra `𝒜`, with free left modules
`K_{mP}` and `K_{mQ}`, and let `N` be a DG left module. Families `ε x` and `ε' y` of elements of
`N`, indexed by the generators, define maps `K_{mP} → N` and `K_{mQ} → N`. A continuation cocycle
`ν` from `mP` to `mQ` is a **homotopy lift** of `ε` along `ε'`
(`TauCeti.RowFiniteContinuationCocycle.IsHomotopyLift`) if the triangle

`K_{mP} —ν→ K_{mQ} —ε'→ N`, `ε : K_{mP} → N`

commutes up to a homotopy: there are `k x` in `N`, of degree `-indP x - 1`, with
`dN (k x) + ∑_y ± m x y · k y = ε x - ∑_y ν x y · ε' y`.

If `ε'` is a quasi-isomorphism and the support of the rows of `mP` is well-founded, homotopy lifts
exist (`TauCeti.RowFiniteContinuationCocycle.exists_isHomotopyLift`) and any two are related by a
parametrized cocycle
(`TauCeti.RowFiniteContinuationCocycle.IsHomotopyLift.nonempty_rowFiniteParametrizedCocycle`).
Homotopy lifts also compose, so a construction by lifting is functorial up to homotopy.

## Main definitions

* `TauCeti.RowFiniteContinuationCocycle.IsHomotopyLift`: homotopy lifts.

## Main results

In the namespace `TauCeti.RowFiniteContinuationCocycle`:

* `exists_isHomotopyLift`, `IsHomotopyLift.nonempty_rowFiniteParametrizedCocycle`: existence and
  uniqueness.
* `isHomotopyLift_refl`, `IsHomotopyLift.comp`: identities and composites.
* `IsHomotopyLift.map`: images under a map of DG left modules.
* `isHomotopyLift_refl_of_homotopy`: homotopic maps out of a DG left module give families related
  by the identity cocycle.

## References

* B. Keller, *Deriving DG categories*, Section 3.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 2.
-/

public section

open Finsupp

namespace TauCeti

universe uR uA uN uN' uP uQ uS

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 d}
  {N : Type uN} [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
  {𝒩 : ℤ → Submodule R N} {dN : N →ₗ[R] N}
  {N' : Type uN'} [AddCommGroup N'] [Module R N'] [Module A N'] [IsScalarTower R A N']
  {𝒩' : ℤ → Submodule R N'} {dN' : N' →ₗ[R] N'}
  {P : Type uP} {indP : P → ℤ} {mP : RowFiniteTwistingCocycle 𝒜 d P indP}
  {Q : Type uQ} {indQ : Q → ℤ} {mQ : RowFiniteTwistingCocycle 𝒜 d Q indQ}
  {S : Type uS} {indS : S → ℤ} {mS : RowFiniteTwistingCocycle 𝒜 d S indS}

namespace RowFiniteContinuationCocycle

/-- **A homotopy lift** of a family `ε` along a family `ε'` of elements of a DG left module `N`: a
continuation cocycle `ν` such that the map `K_{mP} → N` given by `ε` is homotopic to `ν` followed by
the map `K_{mQ} → N` given by `ε'`. The homotopy is given by its values `k x` on the generators,
of degree `-indP x - 1`. -/
def IsHomotopyLift (ν : RowFiniteContinuationCocycle mP mQ) (𝒩 : ℤ → Submodule R N)
    (dN : N →ₗ[R] N) (ε : P → N) (ε' : Q → N) : Prop :=
  ∃ k : P → N, (∀ x, k x ∈ 𝒩 (-indP x - 1)) ∧
    ∀ x, dN (k x) + rowFiniteSignedMap (𝒜 := 𝒜) k (mP.m x) =
      ε x - linearCombination A ε' (ν.ν x)

/-- A homotopy lift is a continuation cocycle with a homotopy, given on the generators. -/
theorem isHomotopyLift_iff {ν : RowFiniteContinuationCocycle mP mQ} {ε : P → N} {ε' : Q → N} :
    ν.IsHomotopyLift 𝒩 dN ε ε' ↔ ∃ k : P → N, (∀ x, k x ∈ 𝒩 (-indP x - 1)) ∧
      ∀ x, dN (k x) + rowFiniteSignedMap (𝒜 := 𝒜) k (mP.m x) =
        ε x - linearCombination A ε' (ν.ν x) :=
  Iff.rfl

variable {ε : P → N} {ε' : Q → N}

/-- The identity cocycle is a homotopy lift of every family along itself. -/
theorem isHomotopyLift_refl : (refl mP hA).IsHomotopyLift 𝒩 dN ε ε :=
  ⟨0, fun _ ↦ zero_mem _, fun x ↦ by simp [rowFiniteSignedMap_apply]⟩

/-- The image of a homotopy lift under a map of DG left modules `N → N'` is a homotopy lift. -/
theorem IsHomotopyLift.map {ν : RowFiniteContinuationCocycle mP mQ}
    (hν : ν.IsHomotopyLift 𝒩 dN ε ε') (g : N →ₗ[A] N')
    (hg : ∀ {i y}, y ∈ 𝒩 i → g y ∈ 𝒩' i) (hgd : ∀ y, g (dN y) = dN' (g y)) :
    ν.IsHomotopyLift 𝒩' dN' (g ∘ ε) (g ∘ ε') := by
  obtain ⟨k, hk, hkd⟩ := hν
  refine ⟨g ∘ k, fun x ↦ hg (hk x), fun x ↦ ?_⟩
  rw [Function.comp_apply, ← hgd, ← LinearMap.map_rowFiniteSignedMap, ← map_add, hkd, map_sub,
    apply_linearCombination]
  rfl

omit [IsScalarTower R A N] in
/-- A map `T` that commutes with homogeneous coefficients up to the Koszul sign carries linear
combinations to signed ones. -/
private theorem rowFiniteSignedMap_comp_eq {T : N →ₗ[R] N'}
    (hT : ∀ {i : ℤ} {a : A}, a ∈ 𝒜 i → ∀ y, T (a • y) = i.negOnePow • (a • T y)) (c : P →₀ A) :
    rowFiniteSignedMap (𝒜 := 𝒜) (T ∘ ε) c = T (linearCombination A ε c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, map_add, hc, hc']
  | single x a =>
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | homogeneous a =>
      rw [rowFiniteSignedMap_single _ _ a.property, linearCombination_single, hT a.property,
        Function.comp_apply]
    | add a a' ha ha' => rw [single_add, map_add, map_add, map_add, ha, ha']

omit [IsScalarTower R A N] in
/-- **Homotopic maps of the target give homotopic families.** Let `ε` solve the cocycle equation of
`mP` in `N`, and let `T : N → N'` have degree `-1`, commute with coefficients up to the Koszul sign,
and satisfy `dN' ∘ T + T ∘ dN = g₀ - g₁`. Then the identity cocycle lifts `g₀ ∘ ε` to `g₁ ∘ ε`. -/
theorem isHomotopyLift_refl_of_homotopy {g₀ g₁ : N → N'} {T : N →ₗ[R] N'}
    (hT : ∀ {i : ℤ} {a : A}, a ∈ 𝒜 i → ∀ y, T (a • y) = i.negOnePow • (a • T y))
    (hTmem : ∀ {i y}, y ∈ 𝒩 i → T y ∈ 𝒩' (i - 1))
    (hTd : ∀ y, dN' (T y) + T (dN y) = g₀ y - g₁ y) (hε : ∀ x, ε x ∈ 𝒩 (-indP x))
    (hεd : ∀ x, linearCombination A ε (mP.m x) = dN (ε x)) :
    (refl mP hA).IsHomotopyLift 𝒩' dN' (g₀ ∘ ε) (g₁ ∘ ε) :=
  ⟨T ∘ ε, fun x ↦ hTmem (hε x), fun x ↦ by
    rw [rowFiniteSignedMap_comp_eq hT, hεd, Function.comp_apply, hTd, refl_ν,
      linearCombination_single, one_smul, Function.comp_apply, Function.comp_apply]⟩

variable [SetLike.GradedSMul 𝒜 𝒩] [DirectSum.Decomposition 𝒩]

/-- **Homotopy lifts compose**: if `ν` lifts `ε` along `ε'` and `μ` lifts `ε'` along `ε''`, then the
composite lifts `ε` along `ε''`. -/
theorem IsHomotopyLift.comp (hN : IsDGLeftModule hA 𝒩 dN) {ε'' : S → N}
    {ν : RowFiniteContinuationCocycle mP mQ} {μ : RowFiniteContinuationCocycle mQ mS}
    (hν : ν.IsHomotopyLift 𝒩 dN ε ε') (hμ : μ.IsHomotopyLift 𝒩 dN ε' ε'') :
    (ν.comp μ hA).IsHomotopyLift 𝒩 dN ε ε'' := by
  obtain ⟨k, hk, hkd⟩ := hν
  obtain ⟨l, hl, hld⟩ := hμ
  refine ⟨fun x ↦ k x + rowFiniteSignedMap (𝒜 := 𝒜) l (ν.ν x), fun x ↦ add_mem (hk x) <| by
    simpa only [sub_eq_add_neg] using rowFiniteSignedMap_mem_of_mem_rowFiniteTotalGrading
      (fun y ↦ by convert hl y using 2; ring)
      (ν.ν_mem_rowFiniteTotalGrading x),
    ν.differential_add_rowFiniteSignedMap_comp hN μ hkd hld⟩

/-- **Homotopy lifts exist** along a quasi-isomorphism: if `ε` solves the cocycle equation of `mP`,
whose rows have well-founded support, and every relative cycle of the map `K_{mQ} → N` given by `ε'`
is a relative boundary, then `ε` has a homotopy lift along `ε'`. -/
theorem exists_isHomotopyLift (hmP : WellFounded fun y x ↦ y ∈ (mP.m x).support)
    (hN : IsDGLeftModule hA 𝒩 dN) (hε : ∀ x, ε x ∈ 𝒩 (-indP x)) (hε' : ∀ y, ε' y ∈ 𝒩 (-indQ y))
    (hεd : ∀ x, linearCombination A ε (mP.m x) = dN (ε x))
    (hε'rel : ∀ c w, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m c = 0 →
      linearCombination A ε' c = dN w →
        ∃ u v, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m u = c ∧
          linearCombination A ε' u + dN v = w) :
    ∃ ν : RowFiniteContinuationCocycle mP mQ, ν.IsHomotopyLift 𝒩 dN ε ε' :=
  exists_rowFiniteContinuationCocycle_homotopy hmP hN hε hε' hεd hε'rel

/-- **Homotopy lifts are unique up to homotopy** along a quasi-isomorphism: a parametrized cocycle
relates any two homotopy lifts of the same family. -/
theorem IsHomotopyLift.nonempty_rowFiniteParametrizedCocycle
    {ν₀ ν₁ : RowFiniteContinuationCocycle mP mQ}
    (h₀ : ν₀.IsHomotopyLift 𝒩 dN ε ε') (h₁ : ν₁.IsHomotopyLift 𝒩 dN ε ε')
    (hmP : WellFounded fun y x ↦ y ∈ (mP.m x).support)
    (hN : IsDGLeftModule hA 𝒩 dN) (hε' : ∀ y, ε' y ∈ 𝒩 (-indQ y))
    (hε'rel : ∀ c w, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m c = 0 →
      linearCombination A ε' c = dN w →
        ∃ u v, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m u = c ∧
          linearCombination A ε' u + dN v = w) :
    Nonempty (RowFiniteParametrizedCocycle ν₀ ν₁) := by
  obtain ⟨k₀, hk₀, hkd₀⟩ := h₀
  obtain ⟨k₁, hk₁, hkd₁⟩ := h₁
  refine ν₀.nonempty_rowFiniteParametrizedCocycle_of_homotopy hmP hN hε' hε'rel ν₁
    (k := k₀ - k₁) (fun x ↦ sub_mem (hk₀ x) (hk₁ x)) fun x ↦ ?_
  rw [Pi.sub_apply, map_sub, rowFiniteSignedMap_sub, LinearMap.sub_apply, sub_add_sub_comm, hkd₀,
    hkd₁, sub_sub_sub_cancel_left]

end RowFiniteContinuationCocycle

end TauCeti
