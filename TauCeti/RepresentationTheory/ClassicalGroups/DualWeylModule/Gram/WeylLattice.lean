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
`gramPoly ℤ N μ hμ` gives a `ℤ`-linear isomorphism (`gramPolyDualLatticeEquiv`) from
`BoundedSSYT N μ → ℤ` onto `normalizedJetDualLattice K N μ hN hμ` — defined via
`LinearMap.BilinForm.dualSubmodule` as the `ℤ`-submodule of
`dualWeylModule K N (fun s : Fin n ↦ μ.rowLen s)` pairing integrally with
`dualWeylModule ℤ N (fun s : Fin n ↦ μ.rowLen s)` under `normalizedJetPairing` (realizing the
Weyl lattice `Δ_ℤ(μ)` inside `∇_K(μ)` in characteristic zero) — intertwining `schurMatrix μ g`
with `mvPolynomialMulLeft (g.map (Int.castRingHom K))ᵀ` and carrying the integral Gram pairing to
`normalizedJetPairing`.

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
* `TauCeti.DualWeylModule.normalizedJetDualLattice`,
  `TauCeti.DualWeylModule.mem_normalizedJetDualLattice_iff`,
  `TauCeti.DualWeylModule.mem_normalizedJetDualLattice_iff_bideterminant`,
  `TauCeti.DualWeylModule.mem_normalizedJetDualLattice_iff_exists_gramPoly`: the
  `normalizedJetPairing`-dual of `dualWeylModule ℤ` inside `dualWeylModule K`, its
  characterization on standard bideterminants, and its identification with the image of
  `gramPoly ℤ N μ hμ` in characteristic zero.
* `TauCeti.DualWeylModule.gramPolyDualLatticeEquiv`,
  `TauCeti.DualWeylModule.coe_gramPolyDualLatticeEquiv_apply`,
  `TauCeti.DualWeylModule.gramPolyDualLatticeEquiv_symm_apply`,
  `TauCeti.DualWeylModule.coe_gramPolyDualLatticeEquiv_schurMatrix_mulVec`,
  `TauCeti.DualWeylModule.normalizedJetPairing_gramPolyDualLatticeEquiv`: the `ℤ`-linear
  isomorphism `(BoundedSSYT N μ → ℤ) ≃ₗ[ℤ] normalizedJetDualLattice K N μ hN hμ`, its inverse
  formula, its Schur equivariance, and its isometry for the Weyl Gram form.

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

section DualLattice

variable (K : Type*) [Field K] (N : ℕ) {n : ℕ} (μ : YoungDiagram)

/-- The `ℤ`-submodule of `dualWeylModule K N (fun s : Fin n ↦ μ.rowLen s)` pairing integrally
with the integral dual Weyl lattice `dualWeylModule ℤ N (fun s : Fin n ↦ μ.rowLen s)` under
`normalizedJetPairing K μ hN hμ`. In characteristic zero, this realizes the Weyl lattice `Δ_ℤ(μ)`
inside `∇_K(μ)`; when `hookNumber K μ hN hμ = 0`, the pairing vanishes and it degenerates to all
of `dualWeylModule K`. -/
noncomputable def normalizedJetDualLattice (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) :
    Submodule ℤ (MvPolynomial (Fin N × Fin n) K) :=
  (dualWeylModule K N (fun s : Fin n ↦ μ.rowLen s)).restrictScalars ℤ ⊓
    (normalizedJetPairing K μ hN hμ).dualSubmodule
      ((dualWeylModule ℤ N (fun s : Fin n ↦ μ.rowLen s)).map
        (MvPolynomial.map (Int.castRingHom K)).toAddMonoidHom.toIntLinearMap)

variable {K N μ}

/-- Membership in `normalizedJetDualLattice K N μ hN hμ`. -/
theorem mem_normalizedJetDualLattice_iff (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n)
    {p : MvPolynomial (Fin N × Fin n) K} :
    p ∈ normalizedJetDualLattice K N μ hN hμ ↔
      p ∈ dualWeylModule K N (fun s : Fin n ↦ μ.rowLen s) ∧
        ∀ q ∈ dualWeylModule ℤ N (fun s : Fin n ↦ μ.rowLen s),
          ∃ m : ℤ, normalizedJetPairing K μ hN hμ p (q.map (Int.castRingHom K)) = m := by
  simp [normalizedJetDualLattice, LinearMap.BilinForm.mem_dualSubmodule, Submodule.mem_one,
    eq_comm]

/-- Membership in `normalizedJetDualLattice K N μ hN hμ` need only be tested on the standard
bideterminants. -/
theorem mem_normalizedJetDualLattice_iff_bideterminant (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n)
    {p : MvPolynomial (Fin N × Fin n) K} :
    p ∈ normalizedJetDualLattice K N μ hN hμ ↔
      p ∈ dualWeylModule K N (fun s : Fin n ↦ μ.rowLen s) ∧
        ∀ U : BoundedSSYT N μ,
          ∃ m : ℤ, normalizedJetPairing K μ hN hμ p (bideterminant K μ hμ (ssytFilling U)) = m := by
  rw [mem_normalizedJetDualLattice_iff]
  refine and_congr_right fun _ ↦ ⟨fun h U ↦ ?_, fun h q hq ↦ ?_⟩
  · simpa only [map_bideterminant] using
      h _ (bideterminant_mem_dualWeylModule ℤ μ hμ (ssytFilling U))
  · rw [← span_bideterminant_ssytFilling_eq ℤ N hμ] at hq
    refine Submodule.span_induction ?_ ⟨0, by simp⟩
      (fun _ _ _ _ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦ ⟨m₁ + m₂, by simp [hm₁, hm₂]⟩)
      (fun a _ _ ⟨m, hm⟩ ↦ ⟨a * m, by rw [map_zsmul, map_zsmul]; simp [hm]⟩) hq
    rintro _ ⟨U, rfl⟩
    simpa only [map_bideterminant] using h U

variable [CharZero K]

/-- **Lattice duality.** Over a field `K` of characteristic zero,
`normalizedJetDualLattice K N μ hN hμ` (the `normalizedJetPairing`-dual of `dualWeylModule ℤ`)
coincides with the image of `BoundedSSYT N μ → ℤ` under `gramPoly ℤ N μ hμ`. -/
theorem mem_normalizedJetDualLattice_iff_exists_gramPoly (hN : μ.colLen 0 ≤ N)
    (hμ : μ.colLen 0 ≤ n) {p : MvPolynomial (Fin N × Fin n) K} :
    p ∈ normalizedJetDualLattice K N μ hN hμ ↔
      ∃ ξ : BoundedSSYT N μ → ℤ, (gramPoly ℤ N μ hμ ξ).map (Int.castRingHom K) = p := by
  rw [mem_normalizedJetDualLattice_iff_bideterminant]
  constructor
  · rintro ⟨hp, hint⟩
    rw [← range_gramPoly (K := K) hμ] at hp
    obtain ⟨ξK, rfl⟩ := hp
    simp only [normalizedJetPairing_gramPoly_bideterminant] at hint
    refine ⟨fun U ↦ (hint U).choose, ?_⟩
    rw [map_gramPoly]
    congr 1
    exact funext fun U ↦ ((hint U).choose_spec).symm
  · rintro ⟨ξ, rfl⟩
    rw [map_gramPoly]
    exact ⟨gramPoly_mem_dualWeylModule hμ _, fun U ↦ ⟨ξ U, by simp⟩⟩

variable (K N μ)

/-- The canonical `ℤ`-linear isomorphism
`(BoundedSSYT N μ → ℤ) ≃ₗ[ℤ] normalizedJetDualLattice K N μ hN hμ` induced by `gramPoly ℤ N μ hμ`.
-/
noncomputable def gramPolyDualLatticeEquiv (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) :
    (BoundedSSYT N μ → ℤ) ≃ₗ[ℤ] normalizedJetDualLattice K N μ hN hμ :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict (normalizedJetDualLattice K N μ hN hμ)
      ((MvPolynomial.map (Int.castRingHom K)).toAddMonoidHom.toIntLinearMap ∘ₗ
        gramPoly ℤ N μ hμ)
      fun ξ ↦ (mem_normalizedJetDualLattice_iff_exists_gramPoly hN hμ).mpr ⟨ξ, rfl⟩)
    ⟨fun ξ η h ↦ gramPoly_injective hμ <|
        MvPolynomial.map_injective (Int.castRingHom K) Int.cast_injective
          (congrArg Subtype.val h),
      fun ⟨p, hp⟩ ↦ by
        obtain ⟨ξ, hξ⟩ := (mem_normalizedJetDualLattice_iff_exists_gramPoly hN hμ).mp hp
        exact ⟨ξ, Subtype.ext hξ⟩⟩

variable {K N μ}

/-- Underlying polynomial of `gramPolyDualLatticeEquiv`. -/
@[simp]
theorem coe_gramPolyDualLatticeEquiv_apply (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n)
    (ξ : BoundedSSYT N μ → ℤ) :
    (gramPolyDualLatticeEquiv K N μ hN hμ ξ : MvPolynomial (Fin N × Fin n) K) =
      (gramPoly ℤ N μ hμ ξ).map (Int.castRingHom K) := by
  rfl

/-- The inverse of `gramPolyDualLatticeEquiv` reads off coordinates by pairing with the standard
bideterminants under `normalizedJetPairing`. -/
@[simp]
theorem gramPolyDualLatticeEquiv_symm_apply (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n)
    (p : normalizedJetDualLattice K N μ hN hμ) (U : BoundedSSYT N μ) :
    ((gramPolyDualLatticeEquiv K N μ hN hμ).symm p U : K) =
      normalizedJetPairing K μ hN hμ p (bideterminant K μ hμ (ssytFilling U)) := by
  have h : (gramPolyDualLatticeEquiv K N μ hN hμ
      ((gramPolyDualLatticeEquiv K N μ hN hμ).symm p) : MvPolynomial (Fin N × Fin n) K) = p :=
    congrArg Subtype.val ((gramPolyDualLatticeEquiv K N μ hN hμ).apply_symm_apply p)
  rw [← h, coe_gramPolyDualLatticeEquiv_apply, map_gramPoly,
    normalizedJetPairing_gramPoly_bideterminant, Function.comp_apply, eq_intCast]

/-- `gramPolyDualLatticeEquiv` intertwines the integral Schur action `schurMatrix μ g` with
`mvPolynomialMulLeft (g.map (Int.castRingHom K))ᵀ`. -/
theorem coe_gramPolyDualLatticeEquiv_schurMatrix_mulVec (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n)
    (g : Matrix (Fin N) (Fin N) ℤ) (ξ : BoundedSSYT N μ → ℤ) :
    (gramPolyDualLatticeEquiv K N μ hN hμ (schurMatrix μ g *ᵥ ξ) :
        MvPolynomial (Fin N × Fin n) K) =
      mvPolynomialMulLeft (g.map (Int.castRingHom K))ᵀ
        (gramPolyDualLatticeEquiv K N μ hN hμ ξ : MvPolynomial (Fin N × Fin n) K) := by
  have hmv : ⇑(Int.castRingHom K) ∘ (schurMatrix μ g *ᵥ ξ) =
      schurMatrix μ (g.map (Int.castRingHom K)) *ᵥ (Int.castRingHom K ∘ ξ) := funext fun i ↦ by
    rw [Function.comp_apply, (Int.castRingHom K).map_mulVec,
      ← schurMatrix_map μ (Int.castRingHom K)]
  rw [coe_gramPolyDualLatticeEquiv_apply, coe_gramPolyDualLatticeEquiv_apply, map_gramPoly,
    map_gramPoly, hmv]
  exact gramPoly_schurMatrix_mulVec hμ (g.map (Int.castRingHom K)) (Int.castRingHom K ∘ ξ)

/-- `gramPolyDualLatticeEquiv` carries the integral Weyl Gram pairing to `normalizedJetPairing`. -/
theorem normalizedJetPairing_gramPolyDualLatticeEquiv (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n)
    (ξ η : BoundedSSYT N μ → ℤ) :
    normalizedJetPairing K μ hN hμ
        (gramPolyDualLatticeEquiv K N μ hN hμ ξ : MvPolynomial (Fin N × Fin n) K)
        (gramPolyDualLatticeEquiv K N μ hN hμ η : MvPolynomial (Fin N × Fin n) K) =
      (ξ ⬝ᵥ (gramMatrix ℤ N μ *ᵥ η) : ℤ) := by
  have hmv : gramMatrix K N μ *ᵥ (Int.castRingHom K ∘ η) =
      ⇑(Int.castRingHom K) ∘ (gramMatrix ℤ N μ *ᵥ η) := funext fun i ↦ by
    rw [Function.comp_apply, ← gramMatrix_map (Int.castRingHom K), (Int.castRingHom K).map_mulVec]
  rw [coe_gramPolyDualLatticeEquiv_apply, coe_gramPolyDualLatticeEquiv_apply, map_gramPoly,
    map_gramPoly, normalizedJetPairing_gramPoly_gramPoly K μ hN hμ, hmv,
    ← (Int.castRingHom K).map_dotProduct, eq_intCast]

end DualLattice

end TauCeti.DualWeylModule
