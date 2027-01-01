/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.GenericHyperplane
public import TauCeti.Geometry.Manifold.Projectivization.HypersurfaceSection

/-!
# Lefschetz hyperplane theorems for a transverse hyperplane

Let `X = complexProjectiveZeroLocus p ⊆ ℂℙⁿ` be the zero locus of a finite family of homogeneous
polynomials and `H = {x_i = 0}` a coordinate hyperplane, so that `X ∩ H` is the zero locus of the
enlarged family `Sum.elim p (fun _ ↦ X i)`. Call `H` transverse to `X` when the cone Jacobian of
this enlarged family is onto at every point of `X ∩ H`. Then the cone Jacobian of `p` alone is onto
there as well, so `X` is smooth along `X ∩ H`, and `X ∩ H` is a complex submanifold of `ℂℙⁿ` of one
dimension less.

The Lefschetz theorems of `TauCeti.Geometry.Manifold.Projectivization.Lefschetz` assume that
`X ∩ H` has a neighbourhood `W` in `X` whose inclusion `(X ∩ H) ↪ W` is a weak homotopy equivalence
(or a homology isomorphism). When `X` is smooth and `H` is transverse to it, this neighbourhood
exists: it is a tubular neighbourhood of the submanifold `X ∩ H` of `X`
(`TauCeti.exists_isOpen_homotopyEquiv_complexProjectiveZeroLocus_notMem_affineOpen`), the case of a
coordinate hyperplane of the tubular neighbourhood of any transverse section of
`TauCeti.Geometry.Manifold.Projectivization.TransverseSection`.

This removes the neighbourhood hypothesis: for a projective zero locus whose affine part `X \ H` is
a smooth complete intersection of dimension `n - |ι|` and a coordinate hyperplane `H` transverse to
`X`, the relative homotopy groups `π_{k+1}(X, X ∩ H)` vanish for `k + 1 < n - |ι|`, the inclusion
`X ∩ H ↪ X` induces surjections on `π_k` for `k < n - |ι|` and bijections for `k + 1 < n - |ι|`,
and the same holds for singular homology with coefficients in any abelian category with
coproducts, together with the vanishing of `H_k(X, X ∩ H)` for `k < n - |ι|`. The smoothness of
`X` along `H`, needed for the tubular neighbourhood, follows from the transversality of `H`.

The same theorems hold for an arbitrary hyperplane `H = {ℓ = 0}`, the zero locus of the
linear form `(Matrix.replicateRow Unit ℓ).toMvPolynomial`, when `X` is smooth off `H` and `H` is
transverse to `X`: the transversality condition is that `Sum.elim p (replicateRow Unit ℓ)` has
surjective cone Jacobian at every point of `X ∩ H`. The linear form is a homogeneous polynomial of
degree `1`, so these are the case `e = 1` of the Lefschetz theorems for a transverse hypersurface
section of `TauCeti.Geometry.Manifold.Projectivization.HypersurfaceSection`. Since almost every
hyperplane is transverse to a smooth `X`
(`TauCeti.ae_forall_mem_mulVec_surjective_jacobiMatrixAt_sumElim`), the relative homotopy and
homology of `(X, X ∩ {ℓ = 0})` vanish below the dimension of `X` for almost every linear form `ℓ`.
The theorems for a coordinate hyperplane are the case `ℓ = Pi.single i 1`.

## Main results

* `TauCeti.mulVec_surjective_jacobiMatrixAt_rep_of_sumElim_X`: transversality of `H` and smoothness
  of `X \ H` in the chart `i` make the cone Jacobian of `p` onto at every point of `X`.
* `TauCeti.exists_isOpen_homotopyEquiv_complexProjectiveZeroLocus_notMem_affineOpen`: for smooth
  `X` and transverse `H`, the inclusion of `X ∩ H` into some open neighbourhood in `X` is a
  homotopy equivalence.
* `TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`,
  `TauCeti.surjective_homotopyGroupMap_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`,
  `TauCeti.bijective_homotopyGroupMap_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`:
  Milnor's relative homotopy Lefschetz theorem (Theorem 7.4) for a transverse hyperplane.
* `TauCeti.isZero_singularHomology_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`,
  `TauCeti.epi_homologyMap_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`,
  `TauCeti.isIso_homologyMap_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`: the
  homological Lefschetz theorem for a transverse hyperplane.
* `TauCeti.exists_joined_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`,
  `TauCeti.joined_complexProjectiveZeroLocus_notMem_affineOpen_iff_of_sumElim_X`: the statements
  on path components.
* `TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_replicateRow`,
  `TauCeti.surjective_homotopyGroupMap_complexProjectiveZeroLocus_replicateRow`,
  `TauCeti.bijective_homotopyGroupMap_complexProjectiveZeroLocus_replicateRow`: Milnor's relative
  homotopy Lefschetz theorem for an arbitrary transverse hyperplane `H = {ℓ = 0}`.
* `TauCeti.isZero_singularHomology_complexProjectiveZeroLocus_replicateRow`,
  `TauCeti.epi_homologyMap_complexProjectiveZeroLocus_replicateRow`,
  `TauCeti.isIso_homologyMap_complexProjectiveZeroLocus_replicateRow`: the homological Lefschetz
  theorem for an arbitrary transverse hyperplane.
* `TauCeti.exists_joined_complexProjectiveZeroLocus_replicateRow`,
  `TauCeti.joined_complexProjectiveZeroLocus_replicateRow_iff`: the statements on path components.
* `TauCeti.ae_subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_replicateRow`,
  `TauCeti.ae_isZero_singularHomology_complexProjectiveZeroLocus_replicateRow`: the relative
  homotopy and homology of `(X, X ∩ {ℓ = 0})` vanish below the dimension of a smooth `X` for
  almost every linear form `ℓ`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 7, Theorem 7.4.
-/

public section

open CategoryTheory Limits Function MvPolynomial Set Topology
open scoped ContDiff ContinuousMap LinearAlgebra.Projectivization Manifold Matrix Topology.Homotopy

universe v w

namespace TauCeti

variable {n : ℕ} {ι : Type*} {p : ι → MvPolynomial (Fin (n + 1)) ℂ} {d : ι → ℕ}

/-- **Smoothness of a zero locus along a transverse hyperplane.** If the dehomogenizations of a
homogeneous family `p` in chart `i` have surjective Jacobian at every common zero, and the
enlarged family `Sum.elim p (fun _ ↦ X i)` has surjective cone Jacobian at every point of the
hyperplane section, then the cone Jacobian of `p` is surjective at every point of its zero
locus. -/
theorem mulVec_surjective_jacobiMatrixAt_rep_of_sumElim_X
    (hp : ∀ m, (p m).IsHomogeneous (d m)) (i : Fin (n + 1))
    (hrank : ∀ z ∈ affineZeroLocus fun m ↦ dehomogenize i (p m),
      Surjective (jacobiMatrixAt (fun m ↦ dehomogenize i (p m)) z).mulVec)
    (htrans : ∀ L ∈ complexProjectiveZeroLocus (Sum.elim p fun _ : Unit ↦ X i),
      Surjective (jacobiMatrixAt (Sum.elim p fun _ : Unit ↦ X i) L.rep).mulVec)
    {L : ℙ ℂ (Fin (n + 1) → ℂ)} (hL : L ∈ complexProjectiveZeroLocus p) :
    Surjective (jacobiMatrixAt p L.rep).mulVec := by
  refine mulVec_surjective_jacobiMatrixAt_rep_of_sumElim (fun L hL hq ↦ ?_) htrans hL
  -- Off the hyperplane, read the rank in the affine chart `i`.
  have hi : L ∈ Projectivization.affineOpen i := by
    rwa [complexProjectiveZeroLocus_X, Set.mem_compl_iff, not_not] at hq
  have ha := (mem_complexProjectiveZeroLocus_iff_eval_affineChart hp hi).1 hL
  have h := (mulVec_surjective_jacobiMatrixAt_dehomogenize_iff i hp ha).1
    (hrank _ (mem_affineZeroLocus.2 ha))
  refine (mulVec_surjective_jacobiMatrixAt_iff_of_mk_eq_mk hp L.rep_ne_zero
    (Fin.insertNth_ne_zero_of_ne_zero one_ne_zero) ?_).2 h
  rw [Projectivization.mk_rep, ← Projectivization.affineChart_symm_apply,
    (Projectivization.affineChart i).left_inv
      (by rwa [Projectivization.affineChart_source])]

/-- **A transverse hyperplane section is a homotopy retract of a neighbourhood.** Let
`X ⊆ ℂℙⁿ` be the zero locus of a homogeneous family `p` with surjective cone Jacobian at every
point, and let the coordinate hyperplane `H = {x_i = 0}` be transverse to `X`: the enlarged
family `Sum.elim p (fun _ ↦ X i)` has surjective cone Jacobian at every point of `X ∩ H`. Then
`X ∩ H` has an open neighbourhood `W` in `X` such that the inclusion `(X ∩ H) ↪ W` is a homotopy
equivalence: a tubular neighbourhood of the submanifold `X ∩ H` of `X`. -/
theorem exists_isOpen_homotopyEquiv_complexProjectiveZeroLocus_notMem_affineOpen [Finite ι]
    (hp : ∀ m, (p m).IsHomogeneous (d m)) (i : Fin (n + 1))
    (hX : ∀ L ∈ complexProjectiveZeroLocus p, Surjective (jacobiMatrixAt p L.rep).mulVec)
    (htrans : ∀ L ∈ complexProjectiveZeroLocus (Sum.elim p fun _ : Unit ↦ X i),
      Surjective (jacobiMatrixAt (Sum.elim p fun _ : Unit ↦ X i) L.rep).mulVec) :
    ∃ W : Set (complexProjectiveZeroLocus p), IsOpen W ∧
      ∃ (hAW : {x : complexProjectiveZeroLocus p |
          (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} ⊆ W)
        (φ : {x : complexProjectiveZeroLocus p |
          (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} ≃ₕ W),
        φ.toFun = ContinuousMap.inclusion hAW := by
  obtain ⟨W, hW, hAW, φ, hφ⟩ :=
    exists_isOpen_homotopyEquiv_complexProjectiveZeroLocus_mem_complexProjectiveZeroLocus hp
      (fun _ : Unit ↦ isHomogeneous_X ℂ i) hX htrans
  have hS : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈ complexProjectiveZeroLocus fun _ : Unit ↦ X i} =
      {x : complexProjectiveZeroLocus p |
        (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} := by
    simp
  refine ⟨W, hW, hS ▸ hAW, (Homeomorph.setCongr hS.symm).toHomotopyEquiv.trans φ,
    ContinuousMap.ext fun x ↦ ?_⟩
  -- Pointwise, both sides are the inclusion of `x` into `W`.
  exact DFunLike.congr_fun hφ _

/-! ### An arbitrary transverse hyperplane -/

section LinearHyperplane

variable {ℓ : Fin (n + 1) → ℂ}

section Lefschetz

variable (hp : ∀ m, (p m).IsHomogeneous (d m))
  (hX : ∀ L ∈ complexProjectiveZeroLocus p,
    L ∉ complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial →
      Surjective (jacobiMatrixAt p L.rep).mulVec)
  (htrans : ∀ L ∈ complexProjectiveZeroLocus
      (Sum.elim p (Matrix.replicateRow Unit ℓ).toMvPolynomial),
    Surjective (jacobiMatrixAt (Sum.elim p (Matrix.replicateRow Unit ℓ).toMvPolynomial)
      L.rep).mulVec)
include hp hX htrans

variable [Fintype ι]

/-- **Path-component surjectivity for a transverse hyperplane section.** Let `X ⊆ ℂℙⁿ` be the
zero locus of a homogeneous family `p` and `H = {ℓ = 0}` a hyperplane such that `X` is smooth off
`H` and `H` is transverse to `X`. If `X` has positive dimension `n - |ι|`, then
every point of `X` is joined by a path in `X` to a point of `X ∩ H`. -/
theorem exists_joined_complexProjectiveZeroLocus_replicateRow (hd : 0 < n - Fintype.card ι)
    (x : complexProjectiveZeroLocus p) :
    ∃ a : {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial},
      Joined (a : complexProjectiveZeroLocus p) x :=
  exists_joined_complexProjectiveZeroLocus_hypersurface hp
    (Matrix.toMvPolynomial_isHomogeneous _ ()) one_ne_zero hX htrans hd x

/-- **Path-component injectivity for a transverse hyperplane section.** Under the hypotheses of
`TauCeti.exists_joined_complexProjectiveZeroLocus_replicateRow`, if `X` has dimension at least
`2`, then two points of `X ∩ H` are joined by a path in `X` if and only if they are joined by a
path in `X ∩ H`. -/
theorem joined_complexProjectiveZeroLocus_replicateRow_iff (hd : 1 < n - Fintype.card ι)
    {a₀ a₁ : {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
      complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial}} :
    Joined (a₀ : complexProjectiveZeroLocus p) (a₁ : complexProjectiveZeroLocus p) ↔
      Joined a₀ a₁ :=
  joined_complexProjectiveZeroLocus_hypersurface_iff hp
    (Matrix.toMvPolynomial_isHomogeneous _ ()) one_ne_zero hX htrans hd

/-- **Relative homotopy Lefschetz theorem for a transverse hyperplane section (Milnor,
Theorem 7.4).** Let `X ⊆ ℂℙⁿ` be the zero locus of a homogeneous family `p` and `H = {ℓ = 0}`
a hyperplane such that `X` is smooth off `H` and `H` is transverse to `X`, so that `X` is a smooth
complete intersection of dimension `n - |ι|`. Then
`π_{k+1}(X, X ∩ H, a₀) = 0` for `k + 1 < n - |ι|`. -/
theorem subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_replicateRow
    {J : Type v} [Finite J] (hJ : Nat.card J + 1 < n - Fintype.card ι)
    (a₀ : {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
      complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial}) :
    Subsingleton (RelHomotopyGroup J
      ⟨TopPair.ofSubset (X := TopCat.of (complexProjectiveZeroLocus p))
        {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
          complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial}, a₀⟩) :=
  subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_hypersurface hp
    (Matrix.toMvPolynomial_isHomogeneous _ ()) one_ne_zero hX htrans hJ a₀

/-- **Homotopy-group surjectivity for a transverse hyperplane section.** Under the hypotheses of
`TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_replicateRow`, the inclusion
`X ∩ H ↪ X` induces a surjection `π_k(X ∩ H, a₀) → π_k(X, a₀)` for `k < n - |ι|`. -/
theorem surjective_homotopyGroupMap_complexProjectiveZeroLocus_replicateRow
    {J : Type v} [Finite J] (hJ : Nat.card J < n - Fintype.card ι)
    (a₀ : {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
      complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial}) :
    Surjective (HomotopyGroup.map (N := J) (x := a₀)
      (ContinuousMap.subtypeVal {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial})
      (rfl : (a₀ : complexProjectiveZeroLocus p) = (a₀ : complexProjectiveZeroLocus p))) :=
  surjective_homotopyGroupMap_complexProjectiveZeroLocus_hypersurface hp
    (Matrix.toMvPolynomial_isHomogeneous _ ()) one_ne_zero hX htrans hJ a₀

/-- **Homotopy-group bijectivity for a transverse hyperplane section.** Under the hypotheses of
`TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_replicateRow`, the inclusion
`X ∩ H ↪ X` induces a bijection `π_k(X ∩ H, a₀) → π_k(X, a₀)` for `k + 1 < n - |ι|`. -/
theorem bijective_homotopyGroupMap_complexProjectiveZeroLocus_replicateRow
    {J : Type v} [Finite J] (hJ : Nat.card J + 1 < n - Fintype.card ι)
    (a₀ : {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
      complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial}) :
    Bijective (HomotopyGroup.map (N := J) (x := a₀)
      (ContinuousMap.subtypeVal {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial})
      (rfl : (a₀ : complexProjectiveZeroLocus p) = (a₀ : complexProjectiveZeroLocus p))) :=
  bijective_homotopyGroupMap_complexProjectiveZeroLocus_hypersurface hp
    (Matrix.toMvPolynomial_isHomogeneous _ ()) one_ne_zero hX htrans hJ a₀

variable {A_cat : Type v} [Category.{w} A_cat] [Abelian A_cat] [HasCoproducts.{0} A_cat]

/-- **Homological Lefschetz epimorphism for a transverse hyperplane section.** Under the
hypotheses of `TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_replicateRow`,
the inclusion `X ∩ H ↪ X` induces an epimorphism `H_k(X ∩ H; R) ⟶ H_k(X; R)` for
`k < n - |ι|`. -/
theorem epi_homologyMap_complexProjectiveZeroLocus_replicateRow (R : A_cat) {k : ℕ}
    (hk : k < n - Fintype.card ι) :
    Epi (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
      {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial}))) R k) :=
  epi_homologyMap_complexProjectiveZeroLocus_hypersurface hp
    (Matrix.toMvPolynomial_isHomogeneous _ ()) one_ne_zero hX htrans R hk

/-- **Homological Lefschetz isomorphism for a transverse hyperplane section.** Under the
hypotheses of `TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_replicateRow`,
the inclusion `X ∩ H ↪ X` induces an isomorphism `H_k(X ∩ H; R) ≅ H_k(X; R)` for
`k + 1 < n - |ι|`. -/
theorem isIso_homologyMap_complexProjectiveZeroLocus_replicateRow (R : A_cat) {k : ℕ}
    (hk : k + 1 < n - Fintype.card ι) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
      {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial}))) R k) :=
  isIso_homologyMap_complexProjectiveZeroLocus_hypersurface hp
    (Matrix.toMvPolynomial_isHomogeneous _ ()) one_ne_zero hX htrans R hk

/-- **Homological weak Lefschetz theorem for a transverse hyperplane section.** Under the
hypotheses of `TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_replicateRow`,
the relative singular homology `H_k(X, X ∩ H; R)` vanishes for `k < n - |ι|`. -/
theorem isZero_singularHomology_complexProjectiveZeroLocus_replicateRow (R : A_cat) {k : ℕ}
    (hk : k < n - Fintype.card ι) :
    IsZero ((TopPair.ofSubset (X := TopCat.of (complexProjectiveZeroLocus p))
      {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial}).singularHomology
      R k) :=
  isZero_singularHomology_complexProjectiveZeroLocus_hypersurface hp
    (Matrix.toMvPolynomial_isHomogeneous _ ()) one_ne_zero hX htrans R hk

end Lefschetz

/-! ### Almost every hyperplane -/

variable [Fintype ι] (hp : ∀ m, (p m).IsHomogeneous (d m))
  (hX : ∀ L ∈ complexProjectiveZeroLocus p, Surjective (jacobiMatrixAt p L.rep).mulVec)
include hp hX

/-- **Relative homotopy Lefschetz theorem for almost every hyperplane.** Let `X ⊆ ℂℙⁿ` be the zero
locus of a homogeneous family `p` whose cone Jacobian is onto at every point, a smooth complete
intersection of dimension `n - |ι|`. For almost every linear form `ℓ`, the relative homotopy sets
`π_{k+1}(X, X ∩ {ℓ = 0}, a₀)` vanish for `k + 1 < n - |ι|` and every basepoint `a₀`. -/
theorem ae_subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_replicateRow {J : Type v}
    [Finite J] (hJ : Nat.card J + 1 < n - Fintype.card ι) :
    ∀ᵐ ℓ : Fin (n + 1) → ℂ, ∀ a₀ : {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial},
      Subsingleton (RelHomotopyGroup J
        ⟨TopPair.ofSubset (X := TopCat.of (complexProjectiveZeroLocus p))
          {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
            complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial}, a₀⟩) := by
  filter_upwards [ae_forall_mem_mulVec_surjective_jacobiMatrixAt_sumElim hp hX] with ℓ htrans a₀
  exact subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_replicateRow hp
    (fun L hL _ ↦ hX L hL) htrans hJ a₀

/-- **Homological weak Lefschetz theorem for almost every hyperplane.** Let `X ⊆ ℂℙⁿ` be the zero
locus of a homogeneous family `p` whose cone Jacobian is onto at every point, a smooth complete
intersection of dimension `n - |ι|`. For almost every linear form `ℓ`, the relative singular
homology `H_k(X, X ∩ {ℓ = 0}; R)` vanishes for every `k < n - |ι|`. -/
theorem ae_isZero_singularHomology_complexProjectiveZeroLocus_replicateRow {A_cat : Type v}
    [Category.{w} A_cat] [Abelian A_cat] [HasCoproducts.{0} A_cat] (R : A_cat) :
    ∀ᵐ ℓ : Fin (n + 1) → ℂ, ∀ k < n - Fintype.card ι,
      IsZero ((TopPair.ofSubset (X := TopCat.of (complexProjectiveZeroLocus p))
        {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
          complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial}).singularHomology
      R k) := by
  filter_upwards [ae_forall_mem_mulVec_surjective_jacobiMatrixAt_sumElim hp hX] with ℓ htrans k hk
  exact isZero_singularHomology_complexProjectiveZeroLocus_replicateRow hp
    (fun L hL _ ↦ hX L hL) htrans R hk

end LinearHyperplane

/-! ### Coordinate hyperplanes

The coordinate hyperplane `{x_i = 0}` is the hyperplane of the linear form `Pi.single i 1`, so the
Lefschetz theorems for it are the case `ℓ = Pi.single i 1` of the theorems above, stated with the
smoothness hypothesis read in the affine chart `i`. -/

/-- The section of `X` by the hyperplane of `Pi.single i 1` is `X ∩ {x_i = 0}`. -/
private theorem setOf_mem_complexProjectiveZeroLocus_replicateRow_single (i : Fin (n + 1)) :
    {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
      complexProjectiveZeroLocus (Matrix.replicateRow Unit (Pi.single i 1)).toMvPolynomial} =
      {x : complexProjectiveZeroLocus p |
        (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} := by
  simp

section Coordinate

variable (hp : ∀ m, (p m).IsHomogeneous (d m)) (i : Fin (n + 1))
  (hrank : ∀ z ∈ affineZeroLocus fun m ↦ dehomogenize i (p m),
    Surjective (jacobiMatrixAt (fun m ↦ dehomogenize i (p m)) z).mulVec)
  (htrans : ∀ L ∈ complexProjectiveZeroLocus (Sum.elim p fun _ : Unit ↦ X i),
    Surjective (jacobiMatrixAt (Sum.elim p fun _ : Unit ↦ X i) L.rep).mulVec)
include hp hrank htrans

/-- The coordinate hypotheses of the theorems below are the hypotheses of the arbitrary-hyperplane
theorems for `ℓ = Pi.single i 1`: `X` is smooth, in particular off `{x_i = 0}`, and this
hyperplane is transverse to `X`. -/
private theorem forall_mulVec_surjective_jacobiMatrixAt_replicateRow_single :
    (∀ L ∈ complexProjectiveZeroLocus p,
      L ∉ complexProjectiveZeroLocus (Matrix.replicateRow Unit (Pi.single i 1)).toMvPolynomial →
        Surjective (jacobiMatrixAt p L.rep).mulVec) ∧
    ∀ L ∈ complexProjectiveZeroLocus
        (Sum.elim p (Matrix.replicateRow Unit (Pi.single i 1)).toMvPolynomial),
      Surjective (jacobiMatrixAt
        (Sum.elim p (Matrix.replicateRow Unit (Pi.single i 1)).toMvPolynomial) L.rep).mulVec := by
  rw [Matrix.toMvPolynomial_replicateRow_single]
  exact ⟨fun L hL _ ↦ mulVec_surjective_jacobiMatrixAt_rep_of_sumElim_X hp i hrank htrans hL,
    htrans⟩

variable [Fintype ι]

/-- **Path-component surjectivity for a transverse hyperplane section.** If the affine part of
the zero locus `X` in chart `i` is a smooth complete intersection of positive dimension and the
hyperplane `x_i = 0` is transverse to `X`, then every point of `X` is joined by a path in `X` to
a point of `X ∩ H`. -/
theorem exists_joined_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X
    (hd : 0 < n - Fintype.card ι) (x : complexProjectiveZeroLocus p) :
    ∃ a : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i},
      Joined (a : complexProjectiveZeroLocus p) x := by
  obtain ⟨hX, htrans'⟩ :=
    forall_mulVec_surjective_jacobiMatrixAt_replicateRow_single hp i hrank htrans
  rw [← setOf_mem_complexProjectiveZeroLocus_replicateRow_single i]
  exact exists_joined_complexProjectiveZeroLocus_replicateRow hp hX htrans' hd x

/-- **Path-component injectivity for a transverse hyperplane section.** If the affine part of the
zero locus `X` in chart `i` is a smooth complete intersection of dimension at least `2` and the
hyperplane `x_i = 0` is transverse to `X`, then two points of `X ∩ H` are joined by a path in `X`
if and only if they are joined by a path in `X ∩ H`. -/
theorem joined_complexProjectiveZeroLocus_notMem_affineOpen_iff_of_sumElim_X
    (hd : 1 < n - Fintype.card ι)
    {a₀ a₁ : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}} :
    Joined (a₀ : complexProjectiveZeroLocus p) (a₁ : complexProjectiveZeroLocus p) ↔
      Joined a₀ a₁ := by
  obtain ⟨hX, htrans'⟩ :=
    forall_mulVec_surjective_jacobiMatrixAt_replicateRow_single hp i hrank htrans
  revert a₀ a₁
  rw [← setOf_mem_complexProjectiveZeroLocus_replicateRow_single i]
  intro a₀ a₁
  exact joined_complexProjectiveZeroLocus_replicateRow_iff hp hX htrans' hd

/-- **Relative homotopy Lefschetz theorem for a transverse hyperplane section (Milnor,
Theorem 7.4).** Let `X ⊆ ℂℙⁿ` be the zero locus of a homogeneous family `p` whose
dehomogenizations in chart `i` have surjective Jacobian at every common zero, so that `X \ H` is
a smooth affine complete intersection of dimension `n - |ι|`, and let the hyperplane
`H = {x_i = 0}` be transverse to `X`. Then `π_{k+1}(X, X ∩ H, a₀) = 0` for `k + 1 < n - |ι|`. -/
theorem subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X
    {J : Type v} [Finite J] (hJ : Nat.card J + 1 < n - Fintype.card ι)
    (a₀ : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}) :
    Subsingleton (RelHomotopyGroup J
      ⟨TopPair.ofSubset (X := TopCat.of (complexProjectiveZeroLocus p))
        {x : complexProjectiveZeroLocus p |
          (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}, a₀⟩) := by
  obtain ⟨hX, htrans'⟩ :=
    forall_mulVec_surjective_jacobiMatrixAt_replicateRow_single hp i hrank htrans
  revert a₀
  rw [← setOf_mem_complexProjectiveZeroLocus_replicateRow_single i]
  intro a₀
  exact subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_replicateRow hp hX htrans' hJ a₀

/-- **Homotopy-group surjectivity for a transverse hyperplane section.** Under the hypotheses of
`TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`,
the inclusion `X ∩ H ↪ X` induces a surjection `π_k(X ∩ H, a₀) → π_k(X, a₀)` for
`k < n - |ι|`. -/
theorem surjective_homotopyGroupMap_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X
    {J : Type v} [Finite J] (hJ : Nat.card J < n - Fintype.card ι)
    (a₀ : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}) :
    Surjective (HomotopyGroup.map (N := J) (x := a₀)
      (ContinuousMap.subtypeVal {x : complexProjectiveZeroLocus p |
        (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i})
      (rfl : (a₀ : complexProjectiveZeroLocus p) = (a₀ : complexProjectiveZeroLocus p))) := by
  obtain ⟨hX, htrans'⟩ :=
    forall_mulVec_surjective_jacobiMatrixAt_replicateRow_single hp i hrank htrans
  revert a₀
  rw [← setOf_mem_complexProjectiveZeroLocus_replicateRow_single i]
  intro a₀
  exact surjective_homotopyGroupMap_complexProjectiveZeroLocus_replicateRow hp hX htrans' hJ a₀

/-- **Homotopy-group bijectivity for a transverse hyperplane section.** Under the hypotheses of
`TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`,
the inclusion `X ∩ H ↪ X` induces a bijection `π_k(X ∩ H, a₀) → π_k(X, a₀)` for
`k + 1 < n - |ι|`. -/
theorem bijective_homotopyGroupMap_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X
    {J : Type v} [Finite J] (hJ : Nat.card J + 1 < n - Fintype.card ι)
    (a₀ : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}) :
    Bijective (HomotopyGroup.map (N := J) (x := a₀)
      (ContinuousMap.subtypeVal {x : complexProjectiveZeroLocus p |
        (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i})
      (rfl : (a₀ : complexProjectiveZeroLocus p) = (a₀ : complexProjectiveZeroLocus p))) := by
  obtain ⟨hX, htrans'⟩ :=
    forall_mulVec_surjective_jacobiMatrixAt_replicateRow_single hp i hrank htrans
  revert a₀
  rw [← setOf_mem_complexProjectiveZeroLocus_replicateRow_single i]
  intro a₀
  exact bijective_homotopyGroupMap_complexProjectiveZeroLocus_replicateRow hp hX htrans' hJ a₀

variable {A_cat : Type v} [Category.{w} A_cat] [Abelian A_cat] [HasCoproducts.{0} A_cat]

/-- **Homological Lefschetz epimorphism for a transverse hyperplane section.** Under the
hypotheses of
`TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`,
the inclusion `X ∩ H ↪ X` induces an epimorphism `H_k(X ∩ H; R) ⟶ H_k(X; R)` for
`k < n - |ι|`. -/
theorem epi_homologyMap_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X (R : A_cat)
    {k : ℕ} (hk : k < n - Fintype.card ι) :
    Epi (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
      {x : complexProjectiveZeroLocus p |
        (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}))) R k) := by
  obtain ⟨hX, htrans'⟩ :=
    forall_mulVec_surjective_jacobiMatrixAt_replicateRow_single hp i hrank htrans
  rw [← setOf_mem_complexProjectiveZeroLocus_replicateRow_single i]
  exact epi_homologyMap_complexProjectiveZeroLocus_replicateRow hp hX htrans' R hk

/-- **Homological Lefschetz isomorphism for a transverse hyperplane section.** Under the
hypotheses of
`TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`,
the inclusion `X ∩ H ↪ X` induces an isomorphism `H_k(X ∩ H; R) ≅ H_k(X; R)` for
`k + 1 < n - |ι|`. -/
theorem isIso_homologyMap_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X (R : A_cat)
    {k : ℕ} (hk : k + 1 < n - Fintype.card ι) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
      {x : complexProjectiveZeroLocus p |
        (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}))) R k) := by
  obtain ⟨hX, htrans'⟩ :=
    forall_mulVec_surjective_jacobiMatrixAt_replicateRow_single hp i hrank htrans
  rw [← setOf_mem_complexProjectiveZeroLocus_replicateRow_single i]
  exact isIso_homologyMap_complexProjectiveZeroLocus_replicateRow hp hX htrans' R hk

/-- **Homological weak Lefschetz theorem for a transverse hyperplane section.** Under the
hypotheses of
`TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`,
the relative singular homology `H_k(X, X ∩ H; R)` vanishes for `k < n - |ι|`. -/
theorem isZero_singularHomology_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X
    (R : A_cat) {k : ℕ} (hk : k < n - Fintype.card ι) :
    IsZero ((TopPair.ofSubset (X := TopCat.of (complexProjectiveZeroLocus p))
      {x : complexProjectiveZeroLocus p |
        (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}).singularHomology R k) := by
  obtain ⟨hX, htrans'⟩ :=
    forall_mulVec_surjective_jacobiMatrixAt_replicateRow_single hp i hrank htrans
  rw [← setOf_mem_complexProjectiveZeroLocus_replicateRow_single i]
  exact isZero_singularHomology_complexProjectiveZeroLocus_replicateRow hp hX htrans' R hk

end Coordinate

end TauCeti
