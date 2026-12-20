/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExponentialPolynomial.Elliptic
public import TauCeti.LinearAlgebra.ExponentialPolynomial.Split
public import TauCeti.LinearAlgebra.ExponentialPolynomial.Unipotent

/-!
# Real multiplicative Jordan decomposition

Every real invertible matrix is a product of commuting elliptic,
hyperbolic, and unipotent factors. The last two come with continuous
paths from the identity. Every algebraic set containing all natural
powers contains all three factors and both paths.

## References

* D. W. Morris, *Ratner's Theorems on Unipotent Flows*, §4.3, Proposition 4.3.3
  and Theorem 4.3.4, [arXiv:math/0310402](https://arxiv.org/abs/math/0310402).
-/

public section

open Matrix Module Set MvPolynomial

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real multiplicative Jordan factors of `g`, including paths for
the hyperbolic and unipotent parts. -/
structure RealJordanDecomposition (g : GeneralLinearGroup ι ℝ) where
  /-- The factor with relatively compact powers. -/
  elliptic : GeneralLinearGroup ι ℝ
  /-- The path with positive real eigenvalues. -/
  hyperbolic : ℝ → GeneralLinearGroup ι ℝ
  /-- The path of unipotent matrices. -/
  unipotent : ℝ → GeneralLinearGroup ι ℝ
  /-- A common basis diagonalizes the path with positive real eigenvalues at time one. -/
  exists_basis : ∃ (b : Basis ι ℝ (ι → ℝ)) (r : ι → ℝ), (∀ i, 0 < r i) ∧
    ∀ t i, (hyperbolic t).val *ᵥ b i = (r i ^ t) • b i
  /-- The product of the three factors is `g`. -/
  eq_mul : g = elliptic * (hyperbolic 1 * unipotent 1)
  /-- The integer powers of the elliptic factor stay in a compact set. -/
  exists_isCompact_zpow_mem :
    ∃ K : Set (GeneralLinearGroup ι ℝ), IsCompact K ∧ ∀ n : ℤ, elliptic ^ n ∈ K
  /-- Subtracting the identity on the unipotent path gives a nilpotent matrix. -/
  isNilpotent_unipotent_sub_one : ∀ t, IsNilpotent ((unipotent t).val - 1)
  /-- The hyperbolic path is continuous. -/
  continuous_hyperbolic : Continuous hyperbolic
  /-- The unipotent path is continuous. -/
  continuous_unipotent : Continuous unipotent
  /-- The hyperbolic path starts at the identity. -/
  hyperbolic_zero : hyperbolic 0 = 1
  /-- The unipotent path starts at the identity. -/
  unipotent_zero : unipotent 0 = 1
  /-- The hyperbolic path is a one-parameter group. -/
  hyperbolic_add : ∀ t s, hyperbolic (t + s) = hyperbolic t * hyperbolic s
  /-- The unipotent path is a one-parameter group. -/
  unipotent_add : ∀ t s, unipotent (t + s) = unipotent t * unipotent s
  /-- The elliptic factor commutes with the hyperbolic path. -/
  commute_elliptic_hyperbolic : ∀ t, Commute elliptic (hyperbolic t)
  /-- The elliptic factor commutes with the unipotent path. -/
  commute_elliptic_unipotent : ∀ t, Commute elliptic (unipotent t)
  /-- The two paths commute. -/
  commute_hyperbolic_unipotent : ∀ t s, Commute (hyperbolic t) (unipotent s)
  /-- The factors and paths satisfy all polynomial equations of the natural powers. -/
  mem_of_isAlgebraicSet : ∀ T : Set (GeneralLinearGroup ι ℝ),
    IsAlgebraicSet (matrixCoordinates (MonoidHom.id _)) T → (∀ n : ℕ, g ^ n ∈ T) →
      elliptic ∈ T ∧ ∀ t, hyperbolic t ∈ T ∧ unipotent t ∈ T

attribute [simp] RealJordanDecomposition.hyperbolic_zero RealJordanDecomposition.unipotent_zero

open ExponentialPolynomial

private theorem commute_of_complexify_eq {F : Point →* Matrix ι ι ℂ}
    {x y : GeneralLinearGroup ι ℝ} {z w : Point}
    (hx : Complex.ofRealHom.mapMatrix x.val = F z)
    (hy : Complex.ofRealHom.mapMatrix y.val = F w) : Commute x y := by
  apply Units.ext
  apply (show Function.Injective (Complex.ofRealHom.mapMatrix (m := ι)) from
    Matrix.map_injective Complex.ofReal_injective)
  rw [Units.val_mul, Units.val_mul, map_mul, map_mul, hx, hy, ← map_mul F, ← map_mul F,
    mul_comm z w]

/-- Every invertible real matrix has a real multiplicative Jordan decomposition. -/
theorem nonempty_realJordanDecomposition (g : GeneralLinearGroup ι ℝ) :
    Nonempty (RealJordanDecomposition g) := by
  obtain ⟨F, hf, hg⟩ :=
    exists_isRegularMatrixFamily (g.isUnit.map Complex.ofRealHom.mapMatrix)
  obtain ⟨h, hc, h0, hm, he⟩ := exists_real_path hf hg isRealPoint_dilation dilation_zero
    dilation_add (fun _ h ↦ h.continuous_dilation)
  obtain ⟨u, uc, u0, um, ue⟩ := exists_real_path hf hg isRealPoint_translation translation_zero
    translation_add (fun _ h ↦ h.continuous_translation)
  obtain ⟨b, d, hd, hb⟩ := exists_basis_of_dilation hf he h0 hm
  let e := g * (h 1 * u 1)⁻¹
  have hprod : e * (h 1 * u 1) = g := inv_mul_cancel_right _ _
  have ee : Complex.ofRealHom.mapMatrix e.val = F phase := by
    apply ((h 1 * u 1).isUnit.map Complex.ofRealHom.mapMatrix).mul_right_cancel
    rw [← map_mul Complex.ofRealHom.mapMatrix, ← Units.val_mul, hprod, ← hg, Units.val_mul,
      map_mul, he, ue, ← map_mul F, ← map_mul F,
      phase_mul_dilation_one_mul_translation_one]
  refine ⟨{
    elliptic := e
    hyperbolic := h
    unipotent := u
    exists_basis := ⟨b, d, hd, hb⟩
    eq_mul := hprod.symm
    exists_isCompact_zpow_mem := exists_compact_of_phase hf ee
    isNilpotent_unipotent_sub_one := fun t ↦ isNilpotent_of_translation hf (ue t)
    continuous_hyperbolic := hc
    continuous_unipotent := uc
    hyperbolic_zero := h0
    unipotent_zero := u0
    hyperbolic_add := hm
    unipotent_add := um
    commute_elliptic_hyperbolic := fun t ↦ commute_of_complexify_eq ee (he t)
    commute_elliptic_unipotent := fun t ↦ commute_of_complexify_eq ee (ue t)
    commute_hyperbolic_unipotent := fun t s ↦ commute_of_complexify_eq (he t) (ue s)
    mem_of_isAlgebraicSet := ?_ }⟩
  intro T ht hp
  have hmem {x : GeneralLinearGroup ι ℝ} {z : Point}
      (hx : Complex.ofRealHom.mapMatrix x.val = F z) : x ∈ T :=
    mem_of_isAlgebraicSet_of_mapMatrix_ofReal_eq hf hg ht hp hx
  exact ⟨hmem ee, fun t ↦ ⟨hmem (he t), hmem (ue t)⟩⟩

namespace RealJordanDecomposition

variable {g : GeneralLinearGroup ι ℝ} (d : RealJordanDecomposition g)
  {H : Subgroup (GeneralLinearGroup ι ℝ)}
  (hH : IsAlgebraicSet (matrixCoordinates (MonoidHom.id _)) (H : Set (GeneralLinearGroup ι ℝ)))
  (hg : g ∈ H)

/-- The two paths determine all the factors. -/
@[ext] theorem ext {p q : RealJordanDecomposition g} (hh : p.hyperbolic = q.hyperbolic)
    (hu : p.unipotent = q.unipotent) : p = q := by
  have he : p.elliptic = q.elliptic := by
    apply mul_right_cancel (b := q.hyperbolic 1 * q.unipotent 1)
    rw [← q.eq_mul, ← hh, ← hu, ← p.eq_mul]
  cases p
  cases q
  simp only at he hh hu
  subst_vars
  rfl

/-- The matrix commutes with every point of the hyperbolic path. -/
theorem commute_hyperbolic (t : ℝ) : Commute g (d.hyperbolic t) := by
  have h : Commute (d.hyperbolic 1) (d.hyperbolic t) := by
    rw [Commute, SemiconjBy, ← d.hyperbolic_add, add_comm, d.hyperbolic_add]
  rw (occs := .pos [1]) [d.eq_mul]
  exact (d.commute_elliptic_hyperbolic t).mul_left
    (h.mul_left (d.commute_hyperbolic_unipotent t 1).symm)

/-- The matrix commutes with every point of the unipotent path. -/
theorem commute_unipotent (t : ℝ) : Commute g (d.unipotent t) := by
  have h : Commute (d.unipotent 1) (d.unipotent t) := by
    rw [Commute, SemiconjBy, ← d.unipotent_add, add_comm, d.unipotent_add]
  rw (occs := .pos [1]) [d.eq_mul]
  exact (d.commute_elliptic_unipotent t).mul_left ((d.commute_hyperbolic_unipotent 1 t).mul_left h)

/-- The matrix commutes with its elliptic factor. -/
theorem commute_elliptic : Commute g d.elliptic := by
  rw (occs := .pos [1]) [d.eq_mul]
  exact (Commute.refl _).mul_left
    ((d.commute_elliptic_hyperbolic 1).symm.mul_left (d.commute_elliptic_unipotent 1).symm)

private theorem component_of_path {u : ℝ → GeneralLinearGroup ι ℝ} (hc : Continuous u)
    (h0 : u 0 = 1) (hu : ∀ t, u t ∈ H) (t : ℝ) :
    (⟨u t, hu t⟩ : H) ∈ connectedComponent 1 :=
  (isPreconnected_range (hc.subtype_mk hu)).subset_connectedComponent
    ⟨0, Subtype.ext h0⟩ (mem_range_self t)

include hH hg

theorem elliptic_mem : d.elliptic ∈ H :=
  (d.mem_of_isAlgebraicSet _ hH (H.pow_mem hg)).1

theorem hyperbolic_mem (t : ℝ) : d.hyperbolic t ∈ H :=
  ((d.mem_of_isAlgebraicSet _ hH (H.pow_mem hg)).2 t).1

theorem unipotent_mem (t : ℝ) : d.unipotent t ∈ H :=
  ((d.mem_of_isAlgebraicSet _ hH (H.pow_mem hg)).2 t).2

theorem hyperbolic_mem_connectedComponent (t : ℝ) :
    (⟨d.hyperbolic t, d.hyperbolic_mem hH hg t⟩ : H) ∈ connectedComponent 1 :=
  component_of_path d.continuous_hyperbolic d.hyperbolic_zero (d.hyperbolic_mem hH hg) t

theorem unipotent_mem_connectedComponent (t : ℝ) :
    (⟨d.unipotent t, d.unipotent_mem hH hg t⟩ : H) ∈ connectedComponent 1 :=
  component_of_path d.continuous_unipotent d.unipotent_zero (d.unipotent_mem hH hg) t

end RealJordanDecomposition

end TauCeti
