/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.JetInverse

/-!
# The Weyl lattice as the normalized-Fischer dual of the dual Weyl lattice

For a Young diagram `μ` with `μ.colLen 0 ≤ N` and `μ.colLen 0 ≤ n`, let `K` be a field of
characteristic zero. Rescaling the jet (Fock) pairing by `(hookNumber K μ hN hμ)⁻¹` defines a
`K`-bilinear form `normalizedJetPairing K μ hN hμ` on `MvPolynomial (Fin N × Fin n) K` under which
the highest-weight bideterminant pairs to `1`.

Under `normalizedJetPairing K μ hN hμ`, the Gram polynomial map `gramPoly K N μ hμ` sends the
standard basis of `BoundedSSYT N μ → K` to the dual basis of the standard bideterminants
`bideterminant K μ hμ (ssytFilling U)`, and carries the Weyl Gram pairing
`ξ ⬝ᵥ (gramMatrix K N μ *ᵥ η)` to `normalizedJetPairing`. Consequently, over `ℤ`,
`gramPoly ℤ N μ hμ` gives a `ℤ`-linear isomorphism (`gramPolyWeylLatticeEquiv`) from
`BoundedSSYT N μ → ℤ` onto the Weyl lattice `weylLattice K N μ hN hμ` — defined via
`LinearMap.BilinForm.dualSubmodule` as the `ℤ`-submodule of
`dualWeylModule K N (fun s : Fin n ↦ μ.rowLen s)` pairing integrally with
`dualWeylModule ℤ N (fun s : Fin n ↦ μ.rowLen s)` under `normalizedJetPairing` — intertwining
`schurMatrix μ g` with `mvPolynomialMulLeft (g.map (Int.castRingHom K))ᵀ` and carrying the
integral Gram pairing to `normalizedJetPairing`.

## Main definitions and results

* `TauCeti.DualWeylModule.normalizedJetPairing`,
  `TauCeti.DualWeylModule.normalizedJetPairing_apply`: the `K`-bilinear jet pairing rescaled by
  `(hookNumber K μ hN hμ)⁻¹`.
* `TauCeti.DualWeylModule.normalizedJetPairing_bideterminant_highestWeight`,
  `TauCeti.DualWeylModule.normalizedJetPairing_gramPoly_bideterminant`,
  `TauCeti.DualWeylModule.normalizedJetPairing_gramPoly_gramPoly`,
  `TauCeti.DualWeylModule.normalizedJetPairing_gramPoly_single`: highest-weight pairing `1`,
  duality with the standard bideterminant basis, and isometry carrying the Weyl Gram pairing and
  Gram matrix to `normalizedJetPairing`.
* `TauCeti.DualWeylModule.weylLattice`, `TauCeti.DualWeylModule.mem_weylLattice_iff`,
  `TauCeti.DualWeylModule.mem_weylLattice_iff_exists_gramPoly`: the Weyl lattice as the
  `normalizedJetPairing`-dual of `dualWeylModule ℤ`, and its identification with the image of
  `gramPoly ℤ N μ hμ`.
* `TauCeti.DualWeylModule.gramPolyWeylLatticeEquiv`,
  `TauCeti.DualWeylModule.coe_gramPolyWeylLatticeEquiv_apply`,
  `TauCeti.DualWeylModule.coe_gramPolyWeylLatticeEquiv_schurMatrix_mulVec`,
  `TauCeti.DualWeylModule.normalizedJetPairing_gramPolyWeylLatticeEquiv`: the `ℤ`-linear
  isomorphism `(BoundedSSYT N μ → ℤ) ≃ₗ[ℤ] weylLattice K N μ hN hμ`, its Schur equivariance, and
  its isometry for the Weyl Gram form.

## References

* J. C. Jantzen, *Representations of algebraic groups*, 2nd ed., Math. Surveys Monogr. **107**,
  Amer. Math. Soc. (2003), II.8: duality of Weyl and dual Weyl lattices.
-/

public section

open Matrix MvPolynomial

namespace TauCeti.DualWeylModule

section NormalizedJetPairing

variable (K : Type*) [Field K] {N n : ℕ} (μ : YoungDiagram)

/-- The normalized Fischer (jet) pairing on `MvPolynomial (Fin N × Fin n) K`, rescaling
`jetPairing` by `(hookNumber K μ hN hμ)⁻¹`. In characteristic zero, `hookNumber K μ hN hμ ≠ 0`
so the highest-weight bideterminant pairs to `1`; when `hookNumber K μ hN hμ = 0`, the form is
identically zero. -/
noncomputable def normalizedJetPairing (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) :
    LinearMap.BilinForm K (MvPolynomial (Fin N × Fin n) K) :=
  (hookNumber K μ hN hμ)⁻¹ •
    jetPairing.compl₂ (MvPolynomial.coeToMvPowerSeries.algHom K).toLinearMap

/-- Evaluation formula for `normalizedJetPairing`. -/
theorem normalizedJetPairing_apply (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n)
    (p q : MvPolynomial (Fin N × Fin n) K) :
    normalizedJetPairing K μ hN hμ p q =
      (hookNumber K μ hN hμ)⁻¹ * jetPairing p (q : MvPowerSeries (Fin N × Fin n) K) := by
  simp [normalizedJetPairing]

variable [CharZero K]

/-- In characteristic zero, the highest-weight bideterminant pairs to `1` under
`normalizedJetPairing`. -/
@[simp]
theorem normalizedJetPairing_bideterminant_highestWeight (hN : μ.colLen 0 ≤ N)
    (hμ : μ.colLen 0 ≤ n) :
    normalizedJetPairing K μ hN hμ
        (bideterminant K μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN)))
        (bideterminant K μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN))) = 1 := by
  rw [normalizedJetPairing_apply, ← hookNumber_def hN hμ,
    inv_mul_cancel₀ (hookNumber_ne_zero hN hμ)]

/-- Under `normalizedJetPairing`, `gramPoly K N μ hμ ξ` pairs with the standard bideterminant
`b_U` to recover the coordinate `ξ U`. -/
@[simp]
theorem normalizedJetPairing_gramPoly_bideterminant (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n)
    (ξ : BoundedSSYT N μ → K) (U : BoundedSSYT N μ) :
    normalizedJetPairing K μ hN hμ (gramPoly K N μ hμ ξ)
        (bideterminant K μ hμ (ssytFilling U)) = ξ U := by
  rw [normalizedJetPairing_apply, jetPairing_gramPoly_bideterminant hN hμ,
    inv_mul_cancel_left₀ (hookNumber_ne_zero hN hμ)]

/-- Under `normalizedJetPairing`, `gramPoly K N μ hμ` carries the Weyl Gram pairing
`ξ ⬝ᵥ (gramMatrix K N μ *ᵥ η)` to `normalizedJetPairing`. -/
theorem normalizedJetPairing_gramPoly_gramPoly (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n)
    (ξ η : BoundedSSYT N μ → K) :
    normalizedJetPairing K μ hN hμ (gramPoly K N μ hμ ξ) (gramPoly K N μ hμ η) =
      ξ ⬝ᵥ (gramMatrix K N μ *ᵥ η) := by
  rw [normalizedJetPairing_apply, jetPairing_gramPoly_gramPoly hN hμ,
    inv_mul_cancel_left₀ (hookNumber_ne_zero hN hμ)]

/-- In the `gramPoly`-image of the standard basis, the Gram matrix of `normalizedJetPairing` is
`gramMatrix K N μ`. -/
theorem normalizedJetPairing_gramPoly_single [DecidableEq (BoundedSSYT N μ)]
    (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) (T U : BoundedSSYT N μ) :
    normalizedJetPairing K μ hN hμ
        (gramPoly K N μ hμ (Pi.single T 1)) (gramPoly K N μ hμ (Pi.single U 1)) =
      gramMatrix K N μ T U := by
  rw [normalizedJetPairing_gramPoly_gramPoly, Matrix.mulVec_single, single_dotProduct]
  simp

end NormalizedJetPairing

section WeylLattice

variable (K : Type*) [Field K] (N : ℕ) {n : ℕ} (μ : YoungDiagram)

/-- The `ℤ`-submodule of `dualWeylModule K N (fun s : Fin n ↦ μ.rowLen s)` pairing integrally
with the integral dual Weyl lattice `dualWeylModule ℤ N (fun s : Fin n ↦ μ.rowLen s)` under
`normalizedJetPairing K μ hN hμ`. In characteristic zero, this is the **Weyl lattice** `Δ_ℤ(μ)`;
when `hookNumber K μ hN hμ = 0`, the pairing vanishes and it degenerates to all of
`dualWeylModule K`. -/
noncomputable def weylLattice (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) :
    Submodule ℤ (MvPolynomial (Fin N × Fin n) K) :=
  (dualWeylModule K N (fun s : Fin n ↦ μ.rowLen s)).restrictScalars ℤ ⊓
    (normalizedJetPairing K μ hN hμ).dualSubmodule
      ((dualWeylModule ℤ N (fun s : Fin n ↦ μ.rowLen s)).map
        (MvPolynomial.map (Int.castRingHom K)).toAddMonoidHom.toIntLinearMap)

variable {K N μ}

/-- Membership in `weylLattice K N μ hN hμ`. -/
theorem mem_weylLattice_iff (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n)
    {p : MvPolynomial (Fin N × Fin n) K} :
    p ∈ weylLattice K N μ hN hμ ↔
      p ∈ dualWeylModule K N (fun s : Fin n ↦ μ.rowLen s) ∧
        ∀ q ∈ dualWeylModule ℤ N (fun s : Fin n ↦ μ.rowLen s),
          ∃ m : ℤ, normalizedJetPairing K μ hN hμ p (q.map (Int.castRingHom K)) = m := by
  simp [weylLattice, LinearMap.BilinForm.mem_dualSubmodule, Submodule.mem_one, eq_comm]

variable [CharZero K]

/-- **Lattice duality.** Over a field `K` of characteristic zero, the Weyl lattice
`weylLattice K N μ hN hμ` (the `normalizedJetPairing`-dual of `dualWeylModule ℤ`) coincides with
the image of `BoundedSSYT N μ → ℤ` under `gramPoly ℤ N μ hμ`. -/
theorem mem_weylLattice_iff_exists_gramPoly (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n)
    {p : MvPolynomial (Fin N × Fin n) K} :
    p ∈ weylLattice K N μ hN hμ ↔
      ∃ ξ : BoundedSSYT N μ → ℤ, (gramPoly ℤ N μ hμ ξ).map (Int.castRingHom K) = p := by
  constructor
  · rw [mem_weylLattice_iff]
    rintro ⟨hp, hint⟩
    rw [← range_gramPoly (K := K) hμ] at hp
    obtain ⟨ξK, rfl⟩ := hp
    have hcoeff : ∀ U : BoundedSSYT N μ, ∃ m : ℤ, ξK U = m := fun U ↦ by
      have hU : bideterminant ℤ μ hμ (ssytFilling U) ∈
          dualWeylModule ℤ N (fun s : Fin n ↦ μ.rowLen s) := by
        rw [← span_bideterminant_ssytFilling_eq ℤ N hμ]
        exact Submodule.subset_span ⟨U, rfl⟩
      obtain ⟨m, hm⟩ := hint _ hU
      rw [map_bideterminant, normalizedJetPairing_gramPoly_bideterminant K μ hN hμ] at hm
      exact ⟨m, hm⟩
    refine ⟨fun U ↦ (hcoeff U).choose, ?_⟩
    rw [map_gramPoly]
    congr 1
    exact funext fun U ↦ ((hcoeff U).choose_spec).symm
  · rintro ⟨ξ, rfl⟩
    rw [weylLattice, Submodule.mem_inf]
    refine ⟨?_, ?_⟩
    · rw [Submodule.restrictScalars_mem, map_gramPoly]
      exact gramPoly_mem_dualWeylModule hμ _
    · rw [← Submodule.span_singleton_le_iff_mem, ← LinearMap.BilinForm.le_flip_dualSubmodule,
        ← span_bideterminant_ssytFilling_eq ℤ N hμ, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨U, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.BilinForm.mem_dualSubmodule]
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [LinearMap.BilinForm.flip_apply, Submodule.mem_one]
      refine ⟨c * ξ U, ?_⟩
      rw [map_zsmul, LinearMap.smul_apply]
      simp [map_gramPoly, map_bideterminant]

variable (K N μ)

/-- The canonical `ℤ`-linear isomorphism `(BoundedSSYT N μ → ℤ) ≃ₗ[ℤ] weylLattice K N μ hN hμ`
induced by `gramPoly ℤ N μ hμ`. -/
noncomputable def gramPolyWeylLatticeEquiv (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) :
    (BoundedSSYT N μ → ℤ) ≃ₗ[ℤ] weylLattice K N μ hN hμ :=
  let f : (BoundedSSYT N μ → ℤ) →ₗ[ℤ] weylLattice K N μ hN hμ :=
    { toFun := fun ξ ↦
        ⟨(gramPoly ℤ N μ hμ ξ).map (Int.castRingHom K),
          (mem_weylLattice_iff_exists_gramPoly hN hμ).mpr ⟨ξ, rfl⟩⟩
      map_add' := fun ξ η ↦ Subtype.ext (by simp)
      map_smul' := fun c ξ ↦ Subtype.ext (by
        simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, map_zsmul]) }
  have hf : Function.Bijective f :=
    ⟨fun ξ η h ↦ gramPoly_injective hμ <|
        MvPolynomial.map_injective (Int.castRingHom K) Int.cast_injective (congrArg Subtype.val h),
      fun ⟨p, hp⟩ ↦ by
        obtain ⟨ξ, hξ⟩ := (mem_weylLattice_iff_exists_gramPoly hN hμ).mp hp
        exact ⟨ξ, Subtype.ext hξ⟩⟩
  LinearEquiv.ofBijective f hf

variable {K N μ}

/-- Underlying polynomial of `gramPolyWeylLatticeEquiv`. -/
@[simp]
theorem coe_gramPolyWeylLatticeEquiv_apply (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n)
    (ξ : BoundedSSYT N μ → ℤ) :
    (gramPolyWeylLatticeEquiv K N μ hN hμ ξ : MvPolynomial (Fin N × Fin n) K) =
      (gramPoly ℤ N μ hμ ξ).map (Int.castRingHom K) := by
  unfold gramPolyWeylLatticeEquiv
  exact congrArg Subtype.val (LinearEquiv.ofBijective_apply (f := _) _)

/-- `gramPolyWeylLatticeEquiv` intertwines the integral Schur action `schurMatrix μ g` with
`mvPolynomialMulLeft (g.map (Int.castRingHom K))ᵀ`. -/
theorem coe_gramPolyWeylLatticeEquiv_schurMatrix_mulVec (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n)
    (g : Matrix (Fin N) (Fin N) ℤ) (ξ : BoundedSSYT N μ → ℤ) :
    (gramPolyWeylLatticeEquiv K N μ hN hμ (schurMatrix μ g *ᵥ ξ) :
        MvPolynomial (Fin N × Fin n) K) =
      mvPolynomialMulLeft (g.map (Int.castRingHom K))ᵀ
        (gramPolyWeylLatticeEquiv K N μ hN hμ ξ : MvPolynomial (Fin N × Fin n) K) := by
  have hmv : ⇑(Int.castRingHom K) ∘ (schurMatrix μ g *ᵥ ξ) =
      schurMatrix μ (g.map (Int.castRingHom K)) *ᵥ (Int.castRingHom K ∘ ξ) := funext fun i ↦ by
    rw [Function.comp_apply, (Int.castRingHom K).map_mulVec,
      ← schurMatrix_map μ (Int.castRingHom K)]
  rw [coe_gramPolyWeylLatticeEquiv_apply, coe_gramPolyWeylLatticeEquiv_apply, map_gramPoly,
    map_gramPoly, hmv]
  exact gramPoly_schurMatrix_mulVec hμ (g.map (Int.castRingHom K)) (Int.castRingHom K ∘ ξ)

/-- `gramPolyWeylLatticeEquiv` carries the integral Weyl Gram pairing to `normalizedJetPairing`. -/
theorem normalizedJetPairing_gramPolyWeylLatticeEquiv (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n)
    (ξ η : BoundedSSYT N μ → ℤ) :
    normalizedJetPairing K μ hN hμ
        (gramPolyWeylLatticeEquiv K N μ hN hμ ξ : MvPolynomial (Fin N × Fin n) K)
        (gramPolyWeylLatticeEquiv K N μ hN hμ η : MvPolynomial (Fin N × Fin n) K) =
      (ξ ⬝ᵥ (gramMatrix ℤ N μ *ᵥ η) : ℤ) := by
  have hmv : gramMatrix K N μ *ᵥ (Int.castRingHom K ∘ η) =
      ⇑(Int.castRingHom K) ∘ (gramMatrix ℤ N μ *ᵥ η) := funext fun i ↦ by
    rw [Function.comp_apply, ← gramMatrix_map (Int.castRingHom K), (Int.castRingHom K).map_mulVec]
  rw [coe_gramPolyWeylLatticeEquiv_apply, coe_gramPolyWeylLatticeEquiv_apply, map_gramPoly,
    map_gramPoly, normalizedJetPairing_gramPoly_gramPoly K μ hN hμ, hmv,
    ← (Int.castRingHom K).map_dotProduct, eq_intCast]

end WeylLattice

end TauCeti.DualWeylModule
