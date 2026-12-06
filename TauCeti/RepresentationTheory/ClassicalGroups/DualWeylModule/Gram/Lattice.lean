/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Denominator
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Poly

/-!
# The Weyl lattice as the dual of the dual Weyl lattice for the normalised Fischer form

Let `K` be a field, `A : Subring K` a subring (for instance `ℤ ⊆ ℚ` or `ℤ ⊆ ℂ`), `μ` a Young
diagram with `μ.colLen 0 ≤ n`, and `c : K` a nonzero scalar such that the Gram matrix
`gramMatrix K N μ` and the jet-pairing matrix `F T U = jetPairing b_T b_U` of the standard
bideterminant basis satisfy `gramMatrix K N μ * F = c • 1`.

The normalised Fischer pairing `(p, q) ↦ c⁻¹ * jetPairing p q` pairs `gramPoly K N μ hμ ξ` with a
standard bideterminant `b_U` to `ξ U`, and carries the Gram pairing
`ξ ⬝ᵥ (gramMatrix K N μ *ᵥ η)` to `c⁻¹ * jetPairing (gramPoly ξ) (gramPoly η)`. Over a field of
characteristic zero, the `A`-submodule `TauCeti.DualWeylModule.weylLattice A N μ hμ c` of
`dualWeylModule K N (fun s ↦ μ.rowLen s)` consisting of polynomials whose normalised Fischer
pairing with every element of the `A`-span of the standard bideterminants lies in `A` is
isomorphic via `gramPoly` to the Weyl lattice `BoundedSSYT N μ → A`, intertwining the Schur
matrix action `schurMatrix μ g` with `mvPolynomialMulLeft gᵀ`.

## Main definitions

* `TauCeti.DualWeylModule.weylLattice`: the dual `A`-lattice of the `A`-span of the standard
  bideterminants inside `dualWeylModule K N (fun s ↦ μ.rowLen s)` for the normalised Fischer
  pairing `c⁻¹ * jetPairing`.
* `TauCeti.DualWeylModule.gramPolyEquivWeylLattice`: the `A`-linear equivalence
  `(BoundedSSYT N μ → A) ≃ₗ[A] weylLattice A N μ hμ c` induced by `gramPoly`.

## Main results

* `TauCeti.DualWeylModule.mem_weylLattice`: membership criterion for `weylLattice`.
* `TauCeti.DualWeylModule.inv_mul_jetPairing_gramPoly_bideterminant`:
  `c⁻¹ * jetPairing (gramPoly K N μ hμ ξ) b_U = ξ U`.
* `TauCeti.DualWeylModule.inv_mul_jetPairing_gramPoly_gramPoly`:
  `c⁻¹ * jetPairing (gramPoly K N μ hμ ξ) (gramPoly K N μ hμ η) = ξ ⬝ᵥ (gramMatrix K N μ *ᵥ η)`.
* `TauCeti.DualWeylModule.gramPoly_mem_weylLattice`: `gramPoly` maps `A`-valued vectors into
  `weylLattice A N μ hμ c`.
* `TauCeti.DualWeylModule.mem_weylLattice_iff_exists_gramPoly`: over a field of characteristic
  zero, `f ∈ weylLattice A N μ hμ c` if and only if `f = gramPoly K N μ hμ (fun T ↦ (ξ T : K))`
  for some `ξ : BoundedSSYT N μ → A`.
* `TauCeti.DualWeylModule.coe_gramPolyEquivWeylLattice_apply`,
  `TauCeti.DualWeylModule.coe_gramPolyEquivWeylLattice_schurMatrix_mulVec`,
  `TauCeti.DualWeylModule.inv_mul_jetPairing_gramPolyEquivWeylLattice`: `gramPolyEquivWeylLattice`
  applies `gramPoly`, intertwines `schurMatrix μ g` with `mvPolynomialMulLeft (g.map A.subtype)ᵀ`,
  and carries the `A`-valued Gram pairing to the normalised Fischer pairing.

## References

* J. C. Jantzen, *Representations of algebraic groups*, 2nd ed., Math. Surveys Monogr. **107**,
  Amer. Math. Soc. (2003): duality between the Weyl and dual Weyl lattices.

Adapted from `src/Lib/GLn/SchurModule/GramMatrix.lean` (`New.fockPairing_toPoly_nablaBasis`,
`New.fockPairing_toPoly_toPoly`) and `src/Lib/GLn/SchurModule/WeylKernel.lean`
(`New.toPoly_injective`, `New.range_toPoly`, `New.toPoly_schur`) in `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix MvPolynomial

namespace TauCeti

namespace DualWeylModule

section Field

variable {K : Type*} [Field K] {N n : ℕ} {μ : YoungDiagram}

/-- The dual `A`-lattice of the `A`-span of the standard bideterminants inside
`dualWeylModule K N (fun s ↦ μ.rowLen s)` with respect to the normalised Fischer pairing
`(p, q) ↦ c⁻¹ * jetPairing p q`. -/
noncomputable def weylLattice (A : Subring K) (N : ℕ) (μ : YoungDiagram)
    (hμ : μ.colLen 0 ≤ n) (c : K) : Submodule A (MvPolynomial (Fin N × Fin n) K) where
  carrier := {f | f ∈ dualWeylModule K N (fun s : Fin n ↦ μ.rowLen s) ∧
    ∀ g ∈ Submodule.span A
      (Set.range fun U : BoundedSSYT N μ ↦ bideterminant K μ hμ (ssytFilling U)),
      c⁻¹ * jetPairing f (g : MvPowerSeries (Fin N × Fin n) K) ∈ A}
  add_mem' := fun ⟨hf₁, hf₂⟩ ⟨hg₁, hg₂⟩ ↦ ⟨add_mem hf₁ hg₁, fun h hh ↦ by
    rw [map_add, LinearMap.add_apply, mul_add]
    exact add_mem (hf₂ h hh) (hg₂ h hh)⟩
  zero_mem' := ⟨zero_mem _, fun _ _ ↦ by simp⟩
  smul_mem' := fun a f ⟨hf₁, hf₂⟩ ↦ ⟨Submodule.smul_mem _ (a : K) hf₁, fun g hg ↦ by
    have hsmul : a • f = (a : K) • f := rfl
    rw [hsmul, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_mem a.property (hf₂ g hg)⟩

/-- Membership in `weylLattice A N μ hμ c`. -/
@[simp]
theorem mem_weylLattice {A : Subring K} {hμ : μ.colLen 0 ≤ n} {c : K}
    {f : MvPolynomial (Fin N × Fin n) K} :
    f ∈ weylLattice A N μ hμ c ↔
      f ∈ dualWeylModule K N (fun s : Fin n ↦ μ.rowLen s) ∧
      ∀ g ∈ Submodule.span A
        (Set.range fun U : BoundedSSYT N μ ↦ bideterminant K μ hμ (ssytFilling U)),
        c⁻¹ * jetPairing f (g : MvPowerSeries (Fin N × Fin n) K) ∈ A :=
  Iff.rfl

/-- **Normalised Fischer pairing with a standard bideterminant.** Given a cleared inverse
`gramMatrix K N μ * F = c • 1` with `c ≠ 0` where `F` is the jet-pairing matrix of the standard
bideterminant basis, `c⁻¹ * jetPairing (gramPoly K N μ hμ ξ) b_U = ξ U`. -/
theorem inv_mul_jetPairing_gramPoly_bideterminant [DecidableEq (BoundedSSYT N μ)]
    (hμ : μ.colLen 0 ≤ n) {c : K} (hc : c ≠ 0)
    (hGF : gramMatrix K N μ * Matrix.of (fun T U : BoundedSSYT N μ ↦
        jetPairing (bideterminant K μ hμ (ssytFilling T))
          (bideterminant K μ hμ (ssytFilling U) : MvPowerSeries (Fin N × Fin n) K)) = c • 1)
    (ξ : BoundedSSYT N μ → K) (U : BoundedSSYT N μ) :
    c⁻¹ * jetPairing (gramPoly K N μ hμ ξ)
      (bideterminant K μ hμ (ssytFilling U) : MvPowerSeries (Fin N × Fin n) K) = ξ U := by
  rw [gramPoly_apply, jetPairing_sum_gramMatrix_mulVec_bideterminant hμ hGF,
    inv_mul_cancel_left₀ hc]

/-- **Normalised Fischer pairing matches the Gram form.** Given `gramMatrix K N μ * F = c • 1`
with `c ≠ 0`, `gramPoly` carries the Gram pairing `ξ ⬝ᵥ (gramMatrix K N μ *ᵥ η)` to the
normalised Fischer pairing `c⁻¹ * jetPairing (gramPoly ξ) (gramPoly η)`. -/
theorem inv_mul_jetPairing_gramPoly_gramPoly [DecidableEq (BoundedSSYT N μ)]
    (hμ : μ.colLen 0 ≤ n) {c : K} (hc : c ≠ 0)
    (hGF : gramMatrix K N μ * Matrix.of (fun T U : BoundedSSYT N μ ↦
        jetPairing (bideterminant K μ hμ (ssytFilling T))
          (bideterminant K μ hμ (ssytFilling U) : MvPowerSeries (Fin N × Fin n) K)) = c • 1)
    (ξ η : BoundedSSYT N μ → K) :
    c⁻¹ * jetPairing (gramPoly K N μ hμ ξ)
      (gramPoly K N μ hμ η : MvPowerSeries (Fin N × Fin n) K) =
      ξ ⬝ᵥ (gramMatrix K N μ *ᵥ η) := by
  rw [gramPoly_apply, gramPoly_apply, jetPairing_sum_gramMatrix_mulVec_sum hμ hGF,
    inv_mul_cancel_left₀ hc]

/-- `gramPoly` maps every `A`-valued vector `ξ : BoundedSSYT N μ → A` into
`weylLattice A N μ hμ c`. -/
theorem gramPoly_mem_weylLattice [DecidableEq (BoundedSSYT N μ)]
    {A : Subring K} (hμ : μ.colLen 0 ≤ n) {c : K} (hc : c ≠ 0)
    (hGF : gramMatrix K N μ * Matrix.of (fun T U : BoundedSSYT N μ ↦
        jetPairing (bideterminant K μ hμ (ssytFilling T))
          (bideterminant K μ hμ (ssytFilling U) : MvPowerSeries (Fin N × Fin n) K)) = c • 1)
    (ξ : BoundedSSYT N μ → A) :
    gramPoly K N μ hμ (fun T ↦ (ξ T : K)) ∈ weylLattice A N μ hμ c := by
  refine ⟨gramPoly_mem_dualWeylModule hμ _, fun g hg ↦ ?_⟩
  refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ ?_) (fun a x _ hx ↦ ?_) hg
  · rintro _ ⟨U, rfl⟩
    rw [inv_mul_jetPairing_gramPoly_bideterminant hμ hc hGF]
    exact (ξ U).property
  · rw [MvPolynomial.coe_add, map_add, mul_add]
    exact add_mem hx hy
  · have hsmul : a • x = (a : K) • x := rfl
    rw [hsmul, MvPolynomial.coe_smul, map_smul, smul_eq_mul, mul_left_comm]
    exact mul_mem a.property hx

end Field

section CharZero

variable {K : Type*} [Field K] [CharZero K] {N n : ℕ} {μ : YoungDiagram}

/-- **Dual-lattice characterization of the Weyl lattice.** Over a field of characteristic zero,
`f ∈ weylLattice A N μ hμ c` if and only if `f = gramPoly K N μ hμ (fun T ↦ (ξ T : K))` for some
`A`-valued vector `ξ : BoundedSSYT N μ → A`. -/
theorem mem_weylLattice_iff_exists_gramPoly [DecidableEq (BoundedSSYT N μ)]
    {A : Subring K} (hμ : μ.colLen 0 ≤ n) {c : K} (hc : c ≠ 0)
    (hGF : gramMatrix K N μ * Matrix.of (fun T U : BoundedSSYT N μ ↦
        jetPairing (bideterminant K μ hμ (ssytFilling T))
          (bideterminant K μ hμ (ssytFilling U) : MvPowerSeries (Fin N × Fin n) K)) = c • 1)
    {f : MvPolynomial (Fin N × Fin n) K} :
    f ∈ weylLattice A N μ hμ c ↔
      ∃ ξ : BoundedSSYT N μ → A, gramPoly K N μ hμ (fun T ↦ (ξ T : K)) = f := by
  constructor
  · rintro ⟨hf_dual, hf_pair⟩
    rw [← range_gramPoly hμ] at hf_dual
    obtain ⟨ξ, rfl⟩ := hf_dual
    refine ⟨fun U ↦ ⟨ξ U, ?_⟩, rfl⟩
    rw [← inv_mul_jetPairing_gramPoly_bideterminant hμ hc hGF ξ U]
    exact hf_pair _ (Submodule.subset_span ⟨U, rfl⟩)
  · rintro ⟨ξ, rfl⟩
    exact gramPoly_mem_weylLattice hμ hc hGF ξ

/-- **Isomorphism between the coordinate Weyl lattice `A^{BoundedSSYT N μ}` and `weylLattice`.**
Over a field of characteristic zero, `gramPoly` induces an `A`-linear equivalence from
`BoundedSSYT N μ → A` onto `weylLattice A N μ hμ c`. -/
noncomputable def gramPolyEquivWeylLattice [DecidableEq (BoundedSSYT N μ)]
    (A : Subring K) (hμ : μ.colLen 0 ≤ n) {c : K} (hc : c ≠ 0)
    (hGF : gramMatrix K N μ * Matrix.of (fun T U : BoundedSSYT N μ ↦
        jetPairing (bideterminant K μ hμ (ssytFilling T))
          (bideterminant K μ hμ (ssytFilling U) : MvPowerSeries (Fin N × Fin n) K)) = c • 1) :
    (BoundedSSYT N μ → A) ≃ₗ[A] weylLattice A N μ hμ c :=
  LinearEquiv.ofBijective
    ({ toFun := fun ξ ↦ ⟨gramPoly K N μ hμ (fun T ↦ (ξ T : K)),
        gramPoly_mem_weylLattice hμ hc hGF ξ⟩
       map_add' := fun ξ η ↦ Subtype.ext (map_add (gramPoly K N μ hμ) (fun T ↦ (ξ T : K))
        (fun T ↦ (η T : K)))
       map_smul' := fun a ξ ↦ Subtype.ext (map_smul (gramPoly K N μ hμ) (a : K)
        (fun T ↦ (ξ T : K))) } : (BoundedSSYT N μ → A) →ₗ[A] weylLattice A N μ hμ c)
    ⟨fun ξ η h ↦ funext fun T ↦ Subtype.ext <|
        congrFun (gramPoly_injective hμ (congrArg Subtype.val h)) T,
      fun ⟨f, hf⟩ ↦ by
        obtain ⟨ξ, hξ⟩ := (mem_weylLattice_iff_exists_gramPoly hμ hc hGF).mp hf
        exact ⟨ξ, Subtype.ext hξ⟩⟩

/-- Underlying polynomial of `gramPolyEquivWeylLattice`. -/
@[simp]
theorem coe_gramPolyEquivWeylLattice_apply [DecidableEq (BoundedSSYT N μ)]
    (A : Subring K) (hμ : μ.colLen 0 ≤ n) {c : K} (hc : c ≠ 0)
    (hGF : gramMatrix K N μ * Matrix.of (fun T U : BoundedSSYT N μ ↦
        jetPairing (bideterminant K μ hμ (ssytFilling T))
          (bideterminant K μ hμ (ssytFilling U) : MvPowerSeries (Fin N × Fin n) K)) = c • 1)
    (ξ : BoundedSSYT N μ → A) :
    (gramPolyEquivWeylLattice A hμ hc hGF ξ : MvPolynomial (Fin N × Fin n) K) =
      gramPoly K N μ hμ (fun T ↦ (ξ T : K)) := by
  unfold gramPolyEquivWeylLattice
  rfl

/-- `gramPolyEquivWeylLattice` intertwines the integral Schur matrix action `schurMatrix μ g`
with the polynomial action `mvPolynomialMulLeft (g.map A.subtype)ᵀ`. -/
theorem coe_gramPolyEquivWeylLattice_schurMatrix_mulVec [DecidableEq (BoundedSSYT N μ)]
    (A : Subring K) (hμ : μ.colLen 0 ≤ n) {c : K} (hc : c ≠ 0)
    (hGF : gramMatrix K N μ * Matrix.of (fun T U : BoundedSSYT N μ ↦
        jetPairing (bideterminant K μ hμ (ssytFilling T))
          (bideterminant K μ hμ (ssytFilling U) : MvPowerSeries (Fin N × Fin n) K)) = c • 1)
    (g : Matrix (Fin N) (Fin N) A) (ξ : BoundedSSYT N μ → A) :
    (gramPolyEquivWeylLattice A hμ hc hGF (schurMatrix μ g *ᵥ ξ) :
        MvPolynomial (Fin N × Fin n) K) =
      mvPolynomialMulLeft (g.map A.subtype)ᵀ (gramPolyEquivWeylLattice A hμ hc hGF ξ) := by
  simp only [coe_gramPolyEquivWeylLattice_apply, ← gramPoly_schurMatrix_mulVec hμ]
  congr 1
  ext T
  rw [schurMatrix_map μ A.subtype g]
  simp [mulVec, dotProduct]

/-- `gramPolyEquivWeylLattice` carries the `A`-valued Gram pairing
`ξ ⬝ᵥ (gramMatrix A N μ *ᵥ η)` to the normalised Fischer pairing `c⁻¹ * jetPairing`. -/
theorem inv_mul_jetPairing_gramPolyEquivWeylLattice [DecidableEq (BoundedSSYT N μ)]
    (A : Subring K) (hμ : μ.colLen 0 ≤ n) {c : K} (hc : c ≠ 0)
    (hGF : gramMatrix K N μ * Matrix.of (fun T U : BoundedSSYT N μ ↦
        jetPairing (bideterminant K μ hμ (ssytFilling T))
          (bideterminant K μ hμ (ssytFilling U) : MvPowerSeries (Fin N × Fin n) K)) = c • 1)
    (ξ η : BoundedSSYT N μ → A) :
    c⁻¹ * jetPairing (gramPolyEquivWeylLattice A hμ hc hGF ξ : MvPolynomial (Fin N × Fin n) K)
      ((gramPolyEquivWeylLattice A hμ hc hGF η : MvPolynomial (Fin N × Fin n) K) :
        MvPowerSeries (Fin N × Fin n) K) =
      ((ξ ⬝ᵥ (gramMatrix A N μ *ᵥ η) : A) : K) := by
  rw [coe_gramPolyEquivWeylLattice_apply, coe_gramPolyEquivWeylLattice_apply,
    inv_mul_jetPairing_gramPoly_gramPoly hμ hc hGF]
  simp [dotProduct, mulVec, ← gramMatrix_map A.subtype]

end CharZero

end DualWeylModule

end TauCeti
