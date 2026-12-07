/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.JetInverse

/-!
# The Weyl lattice as the normalized-Fischer dual of the dual Weyl lattice

For a Young diagram `μ` with `μ.colLen 0 ≤ N` and `μ.colLen 0 ≤ n`, let `K` be a field of
characteristic zero. Normalizing the jet (Fock) pairing by the hook number
`hookNumber K μ hN hμ` defines a `K`-bilinear form `normJetPairing K μ hN hμ` on
`MvPolynomial (Fin N × Fin n) K` taking the value `1` on the highest-weight bideterminant.

Under `normJetPairing K μ hN hμ`, the Gram polynomial map `gramPoly K N μ hμ` sends the standard
basis of `BoundedSSYT N μ → K` to the dual basis of the standard bideterminants
`bideterminant K μ hμ (ssytFilling U)`, and carries the Weyl Gram pairing
`ξ ⬝ᵥ (gramMatrix K N μ *ᵥ η)` to `normJetPairing`. Consequently, over `ℤ`, `gramPoly ℤ N μ hμ`
gives a `ℤ`-linear isomorphism (`gramPolyWeylLatticeEquiv`) from `BoundedSSYT N μ → ℤ` onto the
Weyl lattice `weylLattice K N μ hN hμ` — defined as the `ℤ`-submodule of
`dualWeylModule K N (fun s : Fin n ↦ μ.rowLen s)` pairing integrally with
`dualWeylModule ℤ N (fun s : Fin n ↦ μ.rowLen s)` under `normJetPairing` — intertwining
`schurMatrix μ g` with `mvPolynomialMulLeft (g.map (Int.castRingHom K))ᵀ` and carrying the
integral Gram pairing to `normJetPairing`.

## Main definitions and results

* `TauCeti.DualWeylModule.hookNumber_ne_zero`: the hook number is nonzero in every commutative ring
  of characteristic zero.
* `TauCeti.DualWeylModule.normJetPairing`, `TauCeti.DualWeylModule.normJetPairing_apply`:
  the `K`-bilinear jet pairing normalized by `(hookNumber K μ hN hμ)⁻¹`.
* `TauCeti.DualWeylModule.normJetPairing_bideterminant_highestWeight`,
  `TauCeti.DualWeylModule.normJetPairing_gramPoly_bideterminant`,
  `TauCeti.DualWeylModule.normJetPairing_gramPoly_gramPoly`,
  `TauCeti.DualWeylModule.normJetPairing_gramPoly_single`: normalization at the highest-weight
  bideterminant, duality with the standard bideterminant basis, and isometry carrying the Weyl
  Gram pairing and Gram matrix to `normJetPairing`.
* `TauCeti.DualWeylModule.weylLattice`, `TauCeti.DualWeylModule.mem_weylLattice_iff`,
  `TauCeti.DualWeylModule.mem_weylLattice_iff_exists_gramPoly`: the Weyl lattice as the
  `normJetPairing`-dual of `dualWeylModule ℤ`, and its identification with the image of
  `gramPoly ℤ N μ hμ`.
* `TauCeti.DualWeylModule.gramPolyWeylLatticeEquiv`,
  `TauCeti.DualWeylModule.coe_gramPolyWeylLatticeEquiv_apply`,
  `TauCeti.DualWeylModule.coe_gramPolyWeylLatticeEquiv_schurMatrix_mulVec`,
  `TauCeti.DualWeylModule.normJetPairing_gramPolyWeylLatticeEquiv`: the `ℤ`-linear isomorphism
  `(BoundedSSYT N μ → ℤ) ≃ₗ[ℤ] weylLattice K N μ hN hμ`, its Schur equivariance, and its
  isometry for the Weyl Gram form.

## References

* J. C. Jantzen, *Representations of algebraic groups*, 2nd ed., Math. Surveys Monogr. **107**,
  Amer. Math. Soc. (2003), II.8: duality of Weyl and dual Weyl lattices.
-/

public section

open Matrix MvPolynomial

namespace TauCeti.DualWeylModule

section HookNumber

variable {R : Type*} [CommRing R] [CharZero R] {N n : ℕ} {μ : YoungDiagram}

/-- The hook number `hookNumber R μ hN hμ` is nonzero in every commutative ring of characteristic
zero. -/
theorem hookNumber_ne_zero (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) :
    hookNumber R μ hN hμ ≠ 0 := by
  have hpos : (0 : ℤ) < hookNumber ℤ μ hN hμ := by
    rw [hookNumber_def]
    exact jetPairing_bideterminant_highestWeight_pos ℤ μ hN hμ
  rw [← hookNumber_map (Int.castRingHom R) hN hμ, eq_intCast]
  exact Int.cast_ne_zero.mpr hpos.ne'

end HookNumber

section NormJetPairing

variable (K : Type*) [Field K] {N n : ℕ} (μ : YoungDiagram)

/-- The normalized Fischer (jet) pairing on `MvPolynomial (Fin N × Fin n) K`, dividing
`jetPairing` by `hookNumber K μ hN hμ` so that the highest-weight bideterminant has norm `1`. -/
noncomputable def normJetPairing (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) :
    MvPolynomial (Fin N × Fin n) K →ₗ[K] MvPolynomial (Fin N × Fin n) K →ₗ[K] K :=
  LinearMap.mk₂ K
    (fun p q ↦ (hookNumber K μ hN hμ)⁻¹ * jetPairing p (q : MvPowerSeries (Fin N × Fin n) K))
    (fun p₁ p₂ q ↦ by simp [mul_add])
    (fun c p q ↦ by simp [mul_left_comm])
    (fun p q₁ q₂ ↦ by simp [mul_add])
    (fun c p q ↦ by simp [mul_left_comm])

/-- Evaluation formula for `normJetPairing`. -/
@[simp]
theorem normJetPairing_apply (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n)
    (p q : MvPolynomial (Fin N × Fin n) K) :
    normJetPairing K μ hN hμ p q =
      (hookNumber K μ hN hμ)⁻¹ * jetPairing p (q : MvPowerSeries (Fin N × Fin n) K) := by rfl

variable [CharZero K]

/-- The highest-weight bideterminant has norm `1` under `normJetPairing`. -/
theorem normJetPairing_bideterminant_highestWeight (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) :
    normJetPairing K μ hN hμ
        (bideterminant K μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN)))
        (bideterminant K μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN))) = 1 := by
  rw [normJetPairing_apply, ← hookNumber_def hN hμ, inv_mul_cancel₀ (hookNumber_ne_zero hN hμ)]

/-- Under `normJetPairing`, `gramPoly K N μ hμ ξ` pairs with the standard bideterminant `b_U`
to recover the coordinate `ξ U`. -/
theorem normJetPairing_gramPoly_bideterminant (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n)
    (ξ : BoundedSSYT N μ → K) (U : BoundedSSYT N μ) :
    normJetPairing K μ hN hμ (gramPoly K N μ hμ ξ)
        (bideterminant K μ hμ (ssytFilling U)) = ξ U := by
  rw [normJetPairing_apply, jetPairing_gramPoly_bideterminant hN hμ,
    inv_mul_cancel_left₀ (hookNumber_ne_zero hN hμ)]

/-- Under `normJetPairing`, `gramPoly K N μ hμ` carries the Weyl Gram pairing
`ξ ⬝ᵥ (gramMatrix K N μ *ᵥ η)` to `normJetPairing`. -/
theorem normJetPairing_gramPoly_gramPoly (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n)
    (ξ η : BoundedSSYT N μ → K) :
    normJetPairing K μ hN hμ (gramPoly K N μ hμ ξ) (gramPoly K N μ hμ η) =
      ξ ⬝ᵥ (gramMatrix K N μ *ᵥ η) := by
  rw [normJetPairing_apply, jetPairing_gramPoly_gramPoly hN hμ,
    inv_mul_cancel_left₀ (hookNumber_ne_zero hN hμ)]

/-- In the `gramPoly`-image of the standard basis, the Gram matrix of `normJetPairing` is
`gramMatrix K N μ`. -/
theorem normJetPairing_gramPoly_single [DecidableEq (BoundedSSYT N μ)]
    (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) (T U : BoundedSSYT N μ) :
    normJetPairing K μ hN hμ
        (gramPoly K N μ hμ (Pi.single T 1)) (gramPoly K N μ hμ (Pi.single U 1)) =
      gramMatrix K N μ T U := by
  rw [normJetPairing_gramPoly_gramPoly, Matrix.mulVec_single, single_dotProduct]
  simp

end NormJetPairing

section WeylLattice

variable (K : Type*) [Field K] (N : ℕ) {n : ℕ} (μ : YoungDiagram)

/-- The **Weyl lattice** `Δ_ℤ(μ)` inside `dualWeylModule K N (fun s : Fin n ↦ μ.rowLen s)`:
the `ℤ`-submodule of polynomials in `∇_K(μ)` pairing integrally with every element of the
integral dual Weyl lattice `∇_ℤ(μ)` under `normJetPairing K μ hN hμ`. -/
noncomputable def weylLattice (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) :
    Submodule ℤ (MvPolynomial (Fin N × Fin n) K) where
  carrier := {p | p ∈ dualWeylModule K N (fun s : Fin n ↦ μ.rowLen s) ∧
    ∀ q ∈ dualWeylModule ℤ N (fun s : Fin n ↦ μ.rowLen s),
      ∃ m : ℤ, normJetPairing K μ hN hμ p (q.map (Int.castRingHom K)) = m}
  zero_mem' := ⟨zero_mem _, fun _ _ ↦ ⟨0, by simp⟩⟩
  add_mem' := by
    rintro p₁ p₂ ⟨hp₁, h₁⟩ ⟨hp₂, h₂⟩
    refine ⟨add_mem hp₁ hp₂, fun q hq ↦ ?_⟩
    obtain ⟨m₁, hm₁⟩ := h₁ q hq
    obtain ⟨m₂, hm₂⟩ := h₂ q hq
    exact ⟨m₁ + m₂, by simp [hm₁, hm₂]⟩
  smul_mem' := by
    rintro c p ⟨hp, h⟩
    refine ⟨?_, fun q hq ↦ ?_⟩
    · rw [← Int.cast_smul_eq_zsmul K]
      exact Submodule.smul_mem _ _ hp
    · obtain ⟨m, hm⟩ := h q hq
      exact ⟨c * m, by rw [map_zsmul, LinearMap.smul_apply, hm, zsmul_eq_mul, Int.cast_mul]⟩

variable {K N μ}

/-- Membership in `weylLattice K N μ hN hμ`. -/
theorem mem_weylLattice_iff (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n)
    {p : MvPolynomial (Fin N × Fin n) K} :
    p ∈ weylLattice K N μ hN hμ ↔
      p ∈ dualWeylModule K N (fun s : Fin n ↦ μ.rowLen s) ∧
        ∀ q ∈ dualWeylModule ℤ N (fun s : Fin n ↦ μ.rowLen s),
          ∃ m : ℤ, normJetPairing K μ hN hμ p (q.map (Int.castRingHom K)) = m := Iff.rfl

variable [CharZero K]

/-- **Lattice duality.** Over a field `K` of characteristic zero, the Weyl lattice
`weylLattice K N μ hN hμ` (the `normJetPairing`-dual of `dualWeylModule ℤ`) coincides with the
image of `BoundedSSYT N μ → ℤ` under `gramPoly ℤ N μ hμ`. -/
theorem mem_weylLattice_iff_exists_gramPoly (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n)
    {p : MvPolynomial (Fin N × Fin n) K} :
    p ∈ weylLattice K N μ hN hμ ↔
      ∃ ξ : BoundedSSYT N μ → ℤ, (gramPoly ℤ N μ hμ ξ).map (Int.castRingHom K) = p := by
  constructor
  · rintro ⟨hp, hint⟩
    rw [← range_gramPoly (K := K) hμ] at hp
    obtain ⟨ξK, rfl⟩ := hp
    have hcoeff : ∀ U : BoundedSSYT N μ, ∃ m : ℤ, ξK U = m := fun U ↦ by
      have hU : bideterminant ℤ μ hμ (ssytFilling U) ∈
          dualWeylModule ℤ N (fun s : Fin n ↦ μ.rowLen s) := by
        rw [← span_bideterminant_ssytFilling_eq ℤ N hμ]
        exact Submodule.subset_span ⟨U, rfl⟩
      obtain ⟨m, hm⟩ := hint _ hU
      rw [map_bideterminant, normJetPairing_gramPoly_bideterminant K μ hN hμ] at hm
      exact ⟨m, hm⟩
    refine ⟨fun U ↦ (hcoeff U).choose, ?_⟩
    rw [map_gramPoly]
    congr 1
    exact funext fun U ↦ ((hcoeff U).choose_spec).symm
  · rintro ⟨ξ, rfl⟩
    rw [map_gramPoly]
    refine ⟨gramPoly_mem_dualWeylModule hμ _, fun q hq ↦ ?_⟩
    rw [← span_bideterminant_ssytFilling_eq ℤ N hμ] at hq
    refine Submodule.span_induction ?_ ⟨0, by simp⟩
      (fun _ _ _ _ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦
        ⟨m₁ + m₂, by rw [map_add, map_add, hm₁, hm₂, Int.cast_add]⟩)
      (fun a _ _ ⟨m, hm⟩ ↦ ⟨a * m, by
        rw [map_zsmul, map_zsmul, hm, zsmul_eq_mul, Int.cast_mul]⟩) hq
    rintro _ ⟨U, rfl⟩
    refine ⟨ξ U, ?_⟩
    rw [map_bideterminant, normJetPairing_gramPoly_bideterminant K μ hN hμ]
    rfl

variable (K N μ)

/-- The canonical `ℤ`-linear isomorphism `(BoundedSSYT N μ → ℤ) ≃ₗ[ℤ] weylLattice K N μ hN hμ`
induced by `gramPoly ℤ N μ hμ`. -/
noncomputable def gramPolyWeylLatticeEquiv (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) :
    (BoundedSSYT N μ → ℤ) ≃ₗ[ℤ] weylLattice K N μ hN hμ :=
  LinearEquiv.ofBijective
    { toFun := fun ξ ↦
        ⟨(gramPoly ℤ N μ hμ ξ).map (Int.castRingHom K),
          (mem_weylLattice_iff_exists_gramPoly hN hμ).mpr ⟨ξ, rfl⟩⟩
      map_add' := fun ξ η ↦ Subtype.ext (by simp)
      map_smul' := fun c ξ ↦ Subtype.ext (by
        simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, map_zsmul]) }
    ⟨fun ξ η h ↦ gramPoly_injective hμ <|
        MvPolynomial.map_injective (Int.castRingHom K) Int.cast_injective (congrArg Subtype.val h),
      fun ⟨p, hp⟩ ↦ by
        obtain ⟨ξ, hξ⟩ := (mem_weylLattice_iff_exists_gramPoly hN hμ).mp hp
        exact ⟨ξ, Subtype.ext hξ⟩⟩

variable {K N μ}

/-- Underlying polynomial of `gramPolyWeylLatticeEquiv`. -/
@[simp]
theorem coe_gramPolyWeylLatticeEquiv_apply (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n)
    (ξ : BoundedSSYT N μ → ℤ) :
    (gramPolyWeylLatticeEquiv K N μ hN hμ ξ : MvPolynomial (Fin N × Fin n) K) =
      (gramPoly ℤ N μ hμ ξ).map (Int.castRingHom K) := by rfl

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

/-- `gramPolyWeylLatticeEquiv` carries the integral Weyl Gram pairing to `normJetPairing`. -/
theorem normJetPairing_gramPolyWeylLatticeEquiv (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n)
    (ξ η : BoundedSSYT N μ → ℤ) :
    normJetPairing K μ hN hμ
        (gramPolyWeylLatticeEquiv K N μ hN hμ ξ : MvPolynomial (Fin N × Fin n) K)
        (gramPolyWeylLatticeEquiv K N μ hN hμ η : MvPolynomial (Fin N × Fin n) K) =
      (ξ ⬝ᵥ (gramMatrix ℤ N μ *ᵥ η) : ℤ) := by
  have hmv : gramMatrix K N μ *ᵥ (Int.castRingHom K ∘ η) =
      ⇑(Int.castRingHom K) ∘ (gramMatrix ℤ N μ *ᵥ η) := funext fun i ↦ by
    rw [Function.comp_apply, ← gramMatrix_map (Int.castRingHom K), (Int.castRingHom K).map_mulVec]
  rw [coe_gramPolyWeylLatticeEquiv_apply, coe_gramPolyWeylLatticeEquiv_apply, map_gramPoly,
    map_gramPoly, normJetPairing_gramPoly_gramPoly K μ hN hμ, hmv,
    ← (Int.castRingHom K).map_dotProduct, eq_intCast]

end WeylLattice

end TauCeti.DualWeylModule
