/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExponentialPolynomial.Elliptic
public import TauCeti.LinearAlgebra.ExponentialPolynomial.Split
public import TauCeti.LinearAlgebra.ExponentialPolynomial.Unipotent
public import TauCeti.Topology.Algebra.Group.Connected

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

open Matrix Module Set MvPolynomial Multiplicative
open TauCeti.ExponentialPolynomial

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real multiplicative Jordan factors of `g`, including paths for
the hyperbolic and unipotent parts. -/
structure RealJordanDecomposition (g : GeneralLinearGroup ι ℝ) where
  /-- The factor with relatively compact powers. -/
  elliptic : GeneralLinearGroup ι ℝ
  /-- The path with positive real eigenvalues. -/
  hyperbolic : Multiplicative ℝ →ₜ* GeneralLinearGroup ι ℝ
  /-- The path of unipotent matrices. -/
  unipotent : Multiplicative ℝ →ₜ* GeneralLinearGroup ι ℝ
  /-- A common real basis diagonalizes the entire hyperbolic path.
  At time `t` the eigenvalue on `b i` is `r i ^ t` for a fixed positive `r i`. -/
  exists_basis : ∃ (b : Basis ι ℝ (ι → ℝ)) (r : ι → ℝ), (∀ i, 0 < r i) ∧
    ∀ (t : ℝ) i, (hyperbolic (ofAdd t)).val *ᵥ b i = (r i ^ t) • b i
  /-- The product of the three factors is `g`. -/
  eq_mul : g = elliptic * (hyperbolic (ofAdd 1) * unipotent (ofAdd 1))
  /-- The integer powers of the elliptic factor stay in a compact set. -/
  exists_isCompact_zpow_mem :
    ∃ K : Set (GeneralLinearGroup ι ℝ), IsCompact K ∧ ∀ n : ℤ, elliptic ^ n ∈ K
  /-- Subtracting the identity on the unipotent path gives a nilpotent matrix. -/
  isNilpotent_unipotent_sub_one : ∀ t : ℝ, IsNilpotent ((unipotent (ofAdd t)).val - 1)
  /-- The elliptic factor commutes with the hyperbolic path. -/
  commute_elliptic_hyperbolic : ∀ t : ℝ, Commute elliptic (hyperbolic (ofAdd t))
  /-- The elliptic factor commutes with the unipotent path. -/
  commute_elliptic_unipotent : ∀ t : ℝ, Commute elliptic (unipotent (ofAdd t))
  /-- The two paths commute. -/
  commute_hyperbolic_unipotent : ∀ t s : ℝ, Commute (hyperbolic (ofAdd t)) (unipotent (ofAdd s))
  /-- The three factors come from a single regular extension of the powers of `g`. -/
  exists_isRegularMatrixFamily :
    ∃ F : Point →* Matrix ι ι ℂ, IsRegularMatrixFamily F ∧
      F generator = Complex.ofRealHom.mapMatrix g.val ∧
      Complex.ofRealHom.mapMatrix elliptic.val = F phase ∧
      (∀ t, Complex.ofRealHom.mapMatrix (hyperbolic (ofAdd t)).val = F (dilation t)) ∧
      ∀ t, Complex.ofRealHom.mapMatrix (unipotent (ofAdd t)).val = F (translation t)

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
  obtain ⟨h, he⟩ := exists_real_path hf hg isRealPoint_dilation dilation_zero
    dilation_add (fun _ h ↦ h.continuous_dilation)
  obtain ⟨u, ue⟩ := exists_real_path hf hg isRealPoint_translation translation_zero
    translation_add (fun _ h ↦ h.continuous_translation)
  obtain ⟨b, d, hd, hb⟩ := exists_basis_of_dilation
    (h := fun t ↦ h (ofAdd t)) hf he (by simp) (fun s t ↦ by simp only [ofAdd_add, map_mul])
  let e := g * (h (ofAdd 1) * u (ofAdd 1))⁻¹
  have hprod : e * (h (ofAdd 1) * u (ofAdd 1)) = g := inv_mul_cancel_right _ _
  have ee : Complex.ofRealHom.mapMatrix e.val = F phase := by
    apply ((h (ofAdd 1) * u (ofAdd 1)).isUnit.map Complex.ofRealHom.mapMatrix).mul_right_cancel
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
    isNilpotent_unipotent_sub_one := fun t ↦
      isNilpotent_sub_one_of_mapMatrix_eq_translation hf (ue t)
    commute_elliptic_hyperbolic := fun t ↦ commute_of_complexify_eq ee (he t)
    commute_elliptic_unipotent := fun t ↦ commute_of_complexify_eq ee (ue t)
    commute_hyperbolic_unipotent := fun t s ↦ commute_of_complexify_eq (he t) (ue s)
    exists_isRegularMatrixFamily := ⟨F, hf, hg, ee, he, ue⟩ }⟩

namespace RealJordanDecomposition

variable {g : GeneralLinearGroup ι ℝ} (d : RealJordanDecomposition g)
  {H : Subgroup (GeneralLinearGroup ι ℝ)}
  (hH : IsAlgebraicSet (matrixCoordinates (MonoidHom.id _)) (H : Set (GeneralLinearGroup ι ℝ)))
  (hg : g ∈ H)

/-- The two paths determine all the factors. -/
@[ext] theorem ext {p q : RealJordanDecomposition g} (hh : p.hyperbolic = q.hyperbolic)
    (hu : p.unipotent = q.unipotent) : p = q := by
  have he : p.elliptic = q.elliptic := by
    apply mul_right_cancel (b := q.hyperbolic (ofAdd 1) * q.unipotent (ofAdd 1))
    rw [← q.eq_mul, ← hh, ← hu, ← p.eq_mul]
  cases p
  cases q
  simp only at he hh hu
  subst_vars
  rfl

/-- The values at the generator determine a regular matrix family. In particular,
the two real paths of any two decompositions coincide. -/
instance : Subsingleton (RealJordanDecomposition g) where
  allEq p q := by
    obtain ⟨F, hf, hg, _, hp, up⟩ := p.exists_isRegularMatrixFamily
    obtain ⟨J, hj, hjg, _, hq, uq⟩ := q.exists_isRegularMatrixFamily
    have he : F = J := by
      apply MonoidHom.ext
      exact hf.eq_of_forall_generator_pow hj (fun n ↦ by
        rw [map_pow F generator, map_pow J generator, hg, hjg])
    subst J
    have hinj : Function.Injective (Complex.ofRealHom.mapMatrix (m := ι)) :=
      Matrix.map_injective Complex.ofReal_injective
    apply ext
    · apply ContinuousMonoidHom.ext
      intro t
      obtain ⟨s, rfl⟩ := ofAdd.surjective t
      exact Units.ext (hinj ((hp s).trans (hq s).symm))
    · apply ContinuousMonoidHom.ext
      intro t
      obtain ⟨s, rfl⟩ := ofAdd.surjective t
      exact Units.ext (hinj ((up s).trans (uq s).symm))

/-- The matrix commutes with every point of the hyperbolic path. -/
theorem commute_hyperbolic (t : ℝ) : Commute g (d.hyperbolic (ofAdd t)) := by
  have h := (Commute.all (ofAdd (1 : ℝ)) (ofAdd t)).map d.hyperbolic
  rw (occs := .pos [1]) [d.eq_mul]
  exact (d.commute_elliptic_hyperbolic t).mul_left
    (h.mul_left (d.commute_hyperbolic_unipotent t 1).symm)

/-- The matrix commutes with every point of the unipotent path. -/
theorem commute_unipotent (t : ℝ) : Commute g (d.unipotent (ofAdd t)) := by
  have h := (Commute.all (ofAdd (1 : ℝ)) (ofAdd t)).map d.unipotent
  rw (occs := .pos [1]) [d.eq_mul]
  exact (d.commute_elliptic_unipotent t).mul_left ((d.commute_hyperbolic_unipotent 1 t).mul_left h)

/-- The matrix commutes with its elliptic factor. -/
theorem commute_elliptic : Commute g d.elliptic := by
  rw (occs := .pos [1]) [d.eq_mul]
  exact (Commute.refl _).mul_left
    ((d.commute_elliptic_hyperbolic 1).symm.mul_left (d.commute_elliptic_unipotent 1).symm)

/-- All factors and both paths lie in each algebraic set containing all natural
powers of the matrix. -/
theorem mem_of_isAlgebraicSet (T : Set (GeneralLinearGroup ι ℝ))
    (ht : IsAlgebraicSet (matrixCoordinates (MonoidHom.id _)) T) (hp : ∀ n : ℕ, g ^ n ∈ T) :
    d.elliptic ∈ T ∧ ∀ t : ℝ, d.hyperbolic (ofAdd t) ∈ T ∧ d.unipotent (ofAdd t) ∈ T := by
  obtain ⟨F, hf, hg', ee, he, ue⟩ := d.exists_isRegularMatrixFamily
  have hmem {x : GeneralLinearGroup ι ℝ} {z : Point}
      (hx : Complex.ofRealHom.mapMatrix x.val = F z) : x ∈ T :=
    mem_of_isAlgebraicSet_of_mapMatrix_ofReal_eq hf hg' ht hp hx
  exact ⟨hmem ee, fun t ↦ ⟨hmem (he t), hmem (ue t)⟩⟩

include hH hg

/-- An algebraic subgroup containing the matrix contains its elliptic factor. -/
theorem elliptic_mem : d.elliptic ∈ H :=
  (d.mem_of_isAlgebraicSet _ hH (H.pow_mem hg)).1

/-- An algebraic subgroup containing the matrix contains its entire hyperbolic path. -/
theorem hyperbolic_mem (t : ℝ) : d.hyperbolic (ofAdd t) ∈ H :=
  ((d.mem_of_isAlgebraicSet _ hH (H.pow_mem hg)).2 t).1

/-- An algebraic subgroup containing the matrix contains its entire unipotent path. -/
theorem unipotent_mem (t : ℝ) : d.unipotent (ofAdd t) ∈ H :=
  ((d.mem_of_isAlgebraicSet _ hH (H.pow_mem hg)).2 t).2

/-- For an algebraic subgroup containing the matrix, its hyperbolic path lies
in the identity component of the subgroup. -/
theorem hyperbolic_mem_connectedComponent (t : ℝ) :
    (⟨d.hyperbolic (ofAdd t), d.hyperbolic_mem hH hg t⟩ : H) ∈
      Subgroup.connectedComponentOfOne H := by
  have : ConnectedSpace (Multiplicative ℝ) :=
    ofAdd.surjective.connectedSpace continuous_ofAdd
  have hm (s : Multiplicative ℝ) : d.hyperbolic s ∈ H := by
    simpa only [ofAdd_toAdd] using d.hyperbolic_mem hH hg s.toAdd
  exact d.hyperbolic.mk_mem_connectedComponentOfOne hm (ofAdd t)

/-- For an algebraic subgroup containing the matrix, its unipotent path lies
in the identity component of the subgroup. -/
theorem unipotent_mem_connectedComponent (t : ℝ) :
    (⟨d.unipotent (ofAdd t), d.unipotent_mem hH hg t⟩ : H) ∈
      Subgroup.connectedComponentOfOne H := by
  have : ConnectedSpace (Multiplicative ℝ) :=
    ofAdd.surjective.connectedSpace continuous_ofAdd
  have hm (s : Multiplicative ℝ) : d.unipotent s ∈ H := by
    simpa only [ofAdd_toAdd] using d.unipotent_mem hH hg s.toAdd
  exact d.unipotent.mk_mem_connectedComponentOfOne hm (ofAdd t)

end RealJordanDecomposition

end TauCeti
