/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MatrixHom
public import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.Adelic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.ClosedOrbit
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Denominator

/-!
# Reduction theory for the stabilizer of a vector with closed orbit

Write `𝔸` for the adeles of `ℚ`. Let `φ` be a representation of `GLₙ` on `ℚᵐ`, let `w` be a vector
of `ℚᵐ` whose orbit under `GLₙ(ℝ)` is closed, and let `G` be the stabilizer of `w` in `GLₙ`. Suppose
that `a G(ℝ) a⁻¹` is stable under transposition for some `a` in `GLₙ(ℝ)`. Let `Σ = Σₙ(u, t)` be a
standard Siegel domain with `u ≥ 1 / 2` and `t ≤ 1 / √2`. This file proves that there are
finitely many matrices `c` in `GLₙ(ℚ)` such that every orbit of `G(ℚ)` on `G(𝔸)` meets one of the
sets `c (Σ a × GLₙ(ℤ̂))`.

The proof carries the reduction theory of `GLₙ(𝔸)` over to `G(𝔸)`. Let `x` be in `G(𝔸)`.

* The domain `Σₙ(u, t)` grows when `t` decreases, so we may take `t = 1 / √2 > 0`.
* Since `GLₙ(𝔸) = GLₙ(ℚ) (Σ a × GLₙ(ℤ̂))`, there is `δ` in `GLₙ(ℚ)` with `δ x` in
  `Σ a × GLₙ(ℤ̂)`. As `x` fixes `w`, the rational vector `q = δ • w` is equal to `δ x • w`.
* The finite component of `δ x` lies in the compact group `GLₙ(ℤ̂)`, so `q` lies in a lattice of
  `ℚᵐ` that does not depend on `x`. Its real component lies in `Σ a`, so `q` lies in `Σ • (a • w)`.
* By the theorem of Borel and Harish-Chandra on the lattice points of a closed orbit in a Siegel
  domain, there are only finitely many such vectors `q`. For each of them which is in the orbit of
  `w` under `GLₙ(ℚ)` choose `d` in `GLₙ(ℚ)` with `d • w = q`. Then `d⁻¹ δ` fixes `w`, and it carries
  `x` into `d⁻¹ (Σ a × GLₙ(ℤ̂))`.

## Main results

* `TauCeti.RealSiegel.finite_setOf_exists_mem_adelicDomain_mulVec_eq`: only finitely many vectors of
  `ℚᵐ` have the form `y • w` with `y` in `Σ a × GLₙ(ℤ̂)`.
* `TauCeti.RealSiegel.exists_finite_forall_exists_map_mul_mem_smul_adelicDomain`: reduction theory
  for the stabilizer of `w`.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, Theorem 4.5, p. 17. The quotients there are by right translations, and the sets are
  the inverses of those used here.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix Matrix.GeneralLinearGroup NumberField
  Set
open scoped Pointwise

namespace TauCeti.RealSiegel

open GeneralLinear (matrixHom)

variable {m n : ℕ} {t : ℝ}
  {φ : GeneralLinear.coordinateHopfAlgebra ℚ m →ₐc[ℚ] GeneralLinear.coordinateHopfAlgebra ℚ n}
  {w : Fin m → ℚ} {a : GL (Fin n) ℝ}

/-- An equality `y • w = q` over a `ℚ`-algebra `A`, with rational `w` and `q`, is preserved by every
ring homomorphism `A → B`. -/
private theorem map_mulVec_algebraMap_comp_eq {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B]
    [Algebra ℚ B] (f : A →+* B) {y : GL (Fin n) A} {q : Fin m → ℚ}
    (h : (matrixHom φ A y : Matrix (Fin m) (Fin m) A) *ᵥ (algebraMap ℚ A ∘ w) =
      algebraMap ℚ A ∘ q) :
    (matrixHom φ B (GeneralLinearGroup.map f y) : Matrix (Fin m) (Fin m) B) *ᵥ
      (algebraMap ℚ B ∘ w) = algebraMap ℚ B ∘ q := by
  have hf (v : Fin m → ℚ) : f.toRatAlgHom ∘ algebraMap ℚ A ∘ v = algebraMap ℚ B ∘ v :=
    funext fun i ↦ f.toRatAlgHom.commutes (v i)
  have := GeneralLinear.comp_matrixHom_mulVec φ f.toRatAlgHom y (algebraMap ℚ A ∘ w)
  rwa [h, hf, hf, RingHom.toRatAlgHom_toRingHom, eq_comm] at this

/-- **Rational points of a closed orbit in an adelic Siegel domain.** Let `φ` be a representation of
`GLₙ` on `ℚᵐ`, let `w` be a vector of `ℚᵐ` whose orbit under `GLₙ(ℝ)` is closed, and let `a` be a
matrix in `GLₙ(ℝ)` such that the stabilizer of `a • w` in `GLₙ(ℝ)` is stable under transposition.
For every Siegel domain `Σₙ(u, t)` with `0 < t`, only finitely many vectors of `ℚᵐ` have the form
`y • w` with `y` in `Σₙ(u, t) a × GLₙ(ℤ̂)`. -/
theorem finite_setOf_exists_mem_adelicDomain_mulVec_eq (u : ℝ) (ht : 0 < t)
    (hw : IsClosed (range fun g ↦
      (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ (algebraMap ℚ ℝ ∘ w)))
    (hstab : ∀ g, (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ
        (matrixHom φ ℝ a : Matrix (Fin m) (Fin m) ℝ) *ᵥ (algebraMap ℚ ℝ ∘ w) =
          (matrixHom φ ℝ a : Matrix (Fin m) (Fin m) ℝ) *ᵥ (algebraMap ℚ ℝ ∘ w) →
      (matrixHom φ ℝ (transposeMulEquiv _ g).unop : Matrix (Fin m) (Fin m) ℝ) *ᵥ
        (matrixHom φ ℝ a : Matrix (Fin m) (Fin m) ℝ) *ᵥ (algebraMap ℚ ℝ ∘ w) =
          (matrixHom φ ℝ a : Matrix (Fin m) (Fin m) ℝ) *ᵥ (algebraMap ℚ ℝ ∘ w)) :
    {q : Fin m → ℚ | ∃ y ∈ adelicDomain (MulOpposite.op a • standardDomain n u t),
      (matrixHom φ (AdeleRing ℤ ℚ) y : Matrix (Fin m) (Fin m) (AdeleRing ℤ ℚ)) *ᵥ
        (algebraMap ℚ (AdeleRing ℤ ℚ) ∘ w) = algebraMap ℚ (AdeleRing ℤ ℚ) ∘ q}.Finite := by
  -- The orbits of `w` and of `a • w` are equal.
  have hw' : IsClosed (range fun g ↦ (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ
      (matrixHom φ ℝ a : Matrix (Fin m) (Fin m) ℝ) *ᵥ (algebraMap ℚ ℝ ∘ w)) := by
    simp only [mulVec_mulVec, ← Units.val_mul, ← map_mul]
    exact ((Equiv.mulRight a).surjective.range_comp fun g ↦
      (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ (algebraMap ℚ ℝ ∘ w)) ▸ hw
  -- The vectors `k • w` with `k` in `GLₙ(ℤ̂)` form a compact set, whose rational points lie in `Γ`.
  obtain ⟨Γ, hΓ, hmem⟩ := exists_fg_forall_mem_of_isCompact
    ((isCompact_range_integralGL (R := ℤ) ℚ (Fin n)).image ((Units.continuous_val.comp
      (GeneralLinear.continuous_matrixHom φ)).matrix_mulVec
        (continuous_const (y := algebraMap ℚ (FiniteAdeleRing ℤ ℚ) ∘ w))))
  refine ((finite_image_standardDomain_inter u ht hw' hstab hΓ).preimage
    (f := fun q i ↦ (q i : ℝ)) fun q _ q' _ h ↦ funext fun i ↦
      Rat.cast_injective (congrFun h i)).subset ?_
  rintro q ⟨y, hy, hq⟩
  obtain ⟨⟨s, hs, hsy⟩, hy⟩ := mem_adelicDomain_iff.1 hy
  refine ⟨⟨s, hs, ?_⟩, q, hmem q ⟨_, hy, map_mulVec_algebraMap_comp_eq _ hq⟩, rfl⟩
  have h := map_mulVec_algebraMap_comp_eq AdeleRing.ratRealComponent hq
  rw [← hsy] at h
  dsimp only at h ⊢
  rw [mulVec_mulVec, ← Units.val_mul, ← map_mul, ← op_smul_eq_mul, h]
  exact funext fun i ↦ eq_ratCast _ (q i)

/-- **Reduction theory for the stabilizer of a vector with closed orbit.** Let `φ` be a
representation of `GLₙ` on `ℚᵐ`, let `w` be a vector of `ℚᵐ` whose orbit under `GLₙ(ℝ)` is closed,
and let `a` be a matrix in `GLₙ(ℝ)` such that the stabilizer of `a • w` in `GLₙ(ℝ)` is stable under
transposition. Let `1 / 2 ≤ u` and `t ≤ 1 / √2`. There is a finite subset `C` of `GLₙ(ℚ)` such
that every `x` in `GLₙ(𝔸)` that fixes `w` is carried into `c (Σₙ(u, t) a × GLₙ(ℤ̂))`, for some `c`
in `C`, by a matrix in `GLₙ(ℚ)` that fixes `w`. -/
theorem exists_finite_forall_exists_map_mul_mem_smul_adelicDomain {u : ℝ} (hu : 1 / 2 ≤ u)
    (ht : t ≤ (√2)⁻¹)
    (hw : IsClosed (range fun g ↦
      (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ (algebraMap ℚ ℝ ∘ w)))
    (hstab : ∀ g, (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ
        (matrixHom φ ℝ a : Matrix (Fin m) (Fin m) ℝ) *ᵥ (algebraMap ℚ ℝ ∘ w) =
          (matrixHom φ ℝ a : Matrix (Fin m) (Fin m) ℝ) *ᵥ (algebraMap ℚ ℝ ∘ w) →
      (matrixHom φ ℝ (transposeMulEquiv _ g).unop : Matrix (Fin m) (Fin m) ℝ) *ᵥ
        (matrixHom φ ℝ a : Matrix (Fin m) (Fin m) ℝ) *ᵥ (algebraMap ℚ ℝ ∘ w) =
          (matrixHom φ ℝ a : Matrix (Fin m) (Fin m) ℝ) *ᵥ (algebraMap ℚ ℝ ∘ w)) :
    ∃ C : Set (GL (Fin n) ℚ), C.Finite ∧ ∀ x : GL (Fin n) (AdeleRing ℤ ℚ),
      (matrixHom φ (AdeleRing ℤ ℚ) x : Matrix (Fin m) (Fin m) (AdeleRing ℤ ℚ)) *ᵥ
          (algebraMap ℚ (AdeleRing ℤ ℚ) ∘ w) = algebraMap ℚ (AdeleRing ℤ ℚ) ∘ w →
        ∃ γ : GL (Fin n) ℚ, (matrixHom φ ℚ γ : Matrix (Fin m) (Fin m) ℚ) *ᵥ w = w ∧
          ∃ c ∈ C, GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ)) γ * x ∈
            GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ)) c •
              adelicDomain (MulOpposite.op a • standardDomain n u t) := by
  have hcover : range (GeneralLinearGroup.map (n := Fin n) (Int.castRingHom ℝ)) *
      MulOpposite.op a • standardDomain n u (√2)⁻¹ = univ := by
    rw [mul_smul_comm, range_map_mul_standardDomain hu le_rfl, smul_set_univ]
  -- For the vectors `q` in the orbit of `w` under `GLₙ(ℚ)`, choose `d q` with `d q • w = q`.
  choose! d hd using fun (q : Fin m → ℚ)
    (h : ∃ δ, (matrixHom φ ℚ δ : Matrix (Fin m) (Fin m) ℚ) *ᵥ w = q) ↦ h
  refine ⟨_, (finite_setOf_exists_mem_adelicDomain_mulVec_eq (t := (√2)⁻¹) u (by positivity) hw
    hstab).image fun q ↦ (d q)⁻¹, fun x hx ↦ ?_⟩
  obtain ⟨δ, hδ⟩ := exists_map_mul_mem_adelicDomain hcover x
  have hq := hd _ ⟨δ, rfl⟩
  set q := (matrixHom φ ℚ δ : Matrix (Fin m) (Fin m) ℚ) *ᵥ w with hqδ
  refine ⟨(d q)⁻¹ * δ, ?_, (d q)⁻¹, ⟨q, ⟨_, hδ, ?_⟩, rfl⟩, ?_⟩
  · have h := inv_mulVec_mulVec (matrixHom φ ℚ (d q)) w
    rwa [hq, hqδ, ← map_inv, mulVec_mulVec, ← Units.val_mul, ← map_mul] at h
  · rw [map_mul, Units.val_mul, ← mulVec_mulVec, hx]
    exact (GeneralLinear.comp_matrixHom_mulVec φ (Algebra.ofId ℚ (AdeleRing ℤ ℚ)) δ w).symm
  · rw [map_mul, mul_assoc]
    -- The Siegel domain grows when `t` decreases.
    exact smul_mem_smul_set (adelicDomain_mono
      (smul_set_mono (standardDomain_subset_standardDomain le_rfl ht)) hδ)

end TauCeti.RealSiegel
