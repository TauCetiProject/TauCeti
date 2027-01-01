/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Perfect
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Perfect
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.RelativePosition.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.RelativePosition.Locus
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Translate
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
public import TauCeti.LinearAlgebra.Matrix.SemilinearMap
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Basic
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# Bounded and exact spherical loci of `GL_n` over Witt vectors

Let `k` be a commutative ring, `p` a prime, `r` a natural number, so that `σ = φ ^ r` is a power
of the Witt vector Frobenius, `b ∈ GL_n(W(k)[1/p])` and `μ : Fin n → ℤ` a cocharacter of the
diagonal torus. For a perfect `k`-algebra `S` of characteristic `p` and a `W(S)`-lattice `Λ` in
`W(S)[1/p]ⁿ` (a point of the Witt vector affine Grassmannian `Gr(S)`), write `bσ(Λ)` for the
lattice obtained by base changing `Λ` along `σ` and then translating by the image of `b`.

The bounded spherical locus `X_{≤μ}(b)` consists of the `Λ` such that the relative position
`Inv(Λ, bσ(Λ))` at every perfect field point of `S` is majorized by `μ` (for dominant cocharacters
this is the dominance order, which is the closure order on spherical Schubert cells); the exact
spherical locus `X_μ(b)` consists of those `Λ` for which this relative position is exactly `μ` up to
reordering of the entries. Both are subfunctors of the Witt vector affine Grassmannian, restricted
to the category of perfect `k`-algebras of characteristic `p`.

## Main definitions

* `TauCeti.ADLV.wittFrobeniusGL`: the Frobenius power `σ` acting entrywise on
  `GL_ι(W(A)[1/p])`, for a finite type `ι`.
* `TauCeti.ADLV.wittFrobeniusTwist`: the lattice `bσ(Λ)`.
* `TauCeti.ADLV.wittFrobeniusMulVec`: the semilinear map `x ↦ b σ(x)` on vectors.
* `TauCeti.ADLV.wittFrobeniusTwistHom`: the endomorphism `Λ ↦ bσ(Λ)` of the affine Grassmannian.
* `TauCeti.ADLV.wittBoundedSphericalLocus`: the bounded locus `X_{≤μ}(b)`.
* `TauCeti.ADLV.wittSphericalLocus`: the exact locus `X_μ(b)`.

## Main results

* `TauCeti.ADLV.wittSphericalLocus_le_wittBoundedSphericalLocus`: `X_μ(b) ⊆ X_{≤μ}(b)`.
* `TauCeti.ADLV.wittBoundedSphericalLocus_mono`: `X_{≤μ}(b) ⊆ X_{≤μ'}(b)` when `μ` is
  majorized by `μ'`.
* `TauCeti.ADLV.exists_perm_of_mem_wittSphericalLocus`: over a nonzero ring, `X_μ(b)` and `X_ν(b)`
  meet only if `μ` is a permutation of `ν`.
* `TauCeti.ADLV.exists_ideal_map_mem_wittBoundedSphericalLocus_iff`: `X_{≤μ}(b)` is closed in
  the affine Grassmannian: membership of the base change of a point along `S → T` is cut out by an
  ideal of `S`.
* `TauCeti.ADLV.exists_ideal_map_mem_wittSphericalLocus_iff`: `X_μ(b)` is open in `X_{≤μ}(b)`:
  inside the bounded locus it is cut out by the non-vanishing of an ideal of `S`; together with
  the previous result this makes `X_μ(b)` locally closed.
* `TauCeti.ADLV.isFieldwiseEmbedding_wittBoundedSphericalLocus_ι` and
  `TauCeti.ADLV.isFieldwiseEmbedding_wittSphericalLocus_ι`: whether a lattice over a perfect field
  lies in `X_{≤μ}(b)` or in `X_μ(b)` can be tested over any perfect extension field.
* `TauCeti.ADLV.wittBoundedSphericalLocus_obj_field_eq_biUnion`: on perfect field points,
  `X_{≤μ}(b)` is the union of the `X_ν(b)` over the `ν` majorized by `μ`.
* `TauCeti.ADLV.hasRelativePosition_wittFrobeniusTwist_smul_standard_iff`: the lattices `g Λ₀` and
  `bσ(g Λ₀)` are in relative position `μ` if and only if the coset of `g` is an affine
  Deligne–Lusztig point for `b` and `p^μ`.
* `TauCeti.ADLV.smul_standard_mem_wittSphericalLocus_iff`: on perfect field points, the lattice
  `g Λ₀` lies in `X_μ(b)` if and only if the coset of `g` is an affine Deligne–Lusztig point
  `g⁻¹ b σ(g) ∈ K p^μ K`, comparing with `TauCeti.ADLV.affineDeligneLusztigPoints`.
* `TauCeti.ADLV.smul_mem_wittSphericalLocus_twistedConj_iff`: changing `b` within its
  `σ`-conjugacy class translates the loci.
* `TauCeti.ADLV.wittSphericalLocus_scalar_mul` and
  `TauCeti.ADLV.wittBoundedSphericalLocus_scalar_mul`: replacing `b` by `p ^ c b` and `μ` by
  `μ + (c, …, c)` does not change the loci.
* `TauCeti.ADLV.twistedConjugate_wittMapGL`: base change commutes with `σ`-conjugation.
* `TauCeti.ADLV.wittFrobeniusMulVec_wittMapGL`: the map `x ↦ b σ(x)` over an algebra only depends
  on the image of `b` over an intermediate algebra.
* `TauCeti.ADLV.compLeft_wittFrobeniusMulVec`: base change commutes with `x ↦ b σ(x)`.
* `TauCeti.ADLV.wittFrobeniusMulVec_inverseTranspose_kronecker_vec`: the map `X ↦ A σ(X) D⁻¹` on
  matrices is of the form `x ↦ b σ(x)`.
* `TauCeti.ADLV.wittFrobeniusTwist_le_iff`: `bσ(Λ) ≤ Λ'` means that `b σ(x) ∈ Λ'` for `x ∈ Λ`.
* `TauCeti.ADLV.wittFrobeniusTwist_wittFrobeniusTwist`: the composition of two Frobenius twists.
* `TauCeti.ADLV.wittFrobeniusTwist_bijective`: over a perfect ring with `p = 0`, the Frobenius
  twist is a bijection on lattices, so `TauCeti.ADLV.wittFrobeniusTwistHom` is an isomorphism.
* `TauCeti.ADLV.hasWittRelativePositionLE_wittFrobeniusTwist_iff`: it preserves the bounds on
  relative positions.

## Examples

* `TauCeti.ADLV.wittSphericalLocus_obj_eq_univ_of_subsingleton`: over the zero ring each locus is
  the full (singleton) set of lattices.
* `TauCeti.ADLV.wittBoundedSphericalLocus_eq_wittSphericalLocus_of_subsingleton`: for `n ≤ 1`,
  the case of the torus `G_m`, the bounded and exact loci agree.
* `TauCeti.ADLV.exists_det_wittMapGL_eq_of_mem_wittBoundedSphericalLocus`: a perfect field point
  of `X_{≤μ}(b)` forces `det b ∈ W(K)ˣ p^{Σ μ}`; for `n = 1`, `μ = 0` and `b = p` the loci therefore
  have no perfect field points.
* `TauCeti.ADLV.standard_mem_wittBoundedSphericalLocus_diagGL_iff` and
  `TauCeti.ADLV.standard_mem_wittSphericalLocus_diagGL_iff`: for `b = p^ν` diagonal and
  `S` nonzero the standard lattice lies in `X_{≤μ}(b)` exactly when `ν` is majorized by `μ`, and in
  `X_μ(b)` exactly when `ν` is a permutation of `μ`. For `GL_2`, `b = 1` and `μ = (1, -1)` the
  standard lattice lies in `X_0(1) ⊆ X_{≤μ}(1)` but not in `X_μ(1)`.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §3.1.1 and Lemma 1.22.
* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), Definition 1.1.
-/

public section

open CategoryTheory Matrix TauCeti.FunctorOfPoints.Perfect

namespace TauCeti.ADLV

open AffineGrassmannian ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

section FrobeniusTwist

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A A' : Type*} [CommRing A] [CommRing A']
  [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))]
  [FaithfulSMul (WittVector p A') (Localization.Away (p : WittVector p A'))]

variable (p) in
/-- The `r`-th power `σ = φ ^ r` of the Witt vector Frobenius, acting entrywise on
`GL_ι(W(A)[1/p])`. -/
noncomputable def wittFrobeniusGL (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℕ) (A : Type*)
    [CommRing A] :
    GL ι (Localization.Away (p : 𝕎 A)) →* GL ι (Localization.Away (p : 𝕎 A)) :=
  GeneralLinearGroup.map
    (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r))

omit [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))] in
/-- Unfolds `TauCeti.ADLV.wittFrobeniusGL`. -/
theorem wittFrobeniusGL_def (r : ℕ) : wittFrobeniusGL p ι r A = GeneralLinearGroup.map
    (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r)) :=
  (rfl)

omit [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))] in
/-- The entries of `σ(g)` are the images of the entries of `g` under `φ ^ r`. -/
@[simp]
theorem wittFrobeniusGL_apply (r : ℕ) (g : GL ι (Localization.Away (p : 𝕎 A)))
    (i j : ι) : wittFrobeniusGL p ι r A g i j =
      Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r) (g i j) :=
  GeneralLinearGroup.map_apply _ _ _ _

omit [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))] in
/-- The Frobenius `σ` commutes with the determinant. -/
theorem det_wittFrobeniusGL (r : ℕ) (g : GL ι (Localization.Away (p : 𝕎 A))) :
    GeneralLinearGroup.det (wittFrobeniusGL p ι r A g) =
      Units.map (Localization.awayNatCastMap p
        ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r) : _ →* _) (GeneralLinearGroup.det g) :=
  GeneralLinearGroup.map_det _ _

/-- The lattice `bσ(Λ)`: the base change of `Λ` along `σ = φ ^ r`, translated by `b`. -/
noncomputable def wittFrobeniusTwist (r : ℕ) (b : GL ι (Localization.Away (p : 𝕎 A)))
    (Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) :
    ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A)) (ι → Localization.Away (p : 𝕎 A)) :=
  b • Λ.awayNatCastBaseChange ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r)

/-- Unfolds `TauCeti.ADLV.wittFrobeniusTwist`. -/
theorem wittFrobeniusTwist_def (r : ℕ) (b : GL ι (Localization.Away (p : 𝕎 A)))
    (Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) :
    wittFrobeniusTwist r b Λ =
      b • Λ.awayNatCastBaseChange ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r) :=
  (rfl)

/-- The Frobenius twist is semilinear: `bσ(g Λ) = b σ(g) σ(Λ)`. -/
theorem wittFrobeniusTwist_smul (r : ℕ) (b g : GL ι (Localization.Away (p : 𝕎 A)))
    (Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) :
    wittFrobeniusTwist r b (g • Λ) = (b * wittFrobeniusGL p ι r A g) •
      Λ.awayNatCastBaseChange ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r) := by
  rw [wittFrobeniusTwist, awayNatCastBaseChange_GL_smul, mul_smul, wittFrobeniusGL]

/-- The Frobenius twist for a product: `(a b)σ(Λ) = a (bσ(Λ))`. -/
theorem wittFrobeniusTwist_mul (r : ℕ) (a b : GL ι (Localization.Away (p : 𝕎 A)))
    (Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) :
    wittFrobeniusTwist r (a * b) Λ = a • wittFrobeniusTwist r b Λ := by
  rw [wittFrobeniusTwist, mul_smul, wittFrobeniusTwist]

/-- On the lattice `g Λ₀` the Frobenius twist is `bσ(g Λ₀) = b σ(g) Λ₀`. -/
theorem wittFrobeniusTwist_smul_standard (r : ℕ)
    (b g : GL ι (Localization.Away (p : 𝕎 A))) :
    wittFrobeniusTwist r b (g • standard (𝕎 A) (Localization.Away (p : 𝕎 A)) ι) =
      (b * wittFrobeniusGL p ι r A g) •
        standard (𝕎 A) (Localization.Away (p : 𝕎 A)) ι := by
  rw [wittFrobeniusTwist_smul, awayNatCastBaseChange_standard]

omit [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))] in
/-- The Frobenius `σ` preserves the integral subgroup `GL_ι(W(A))` of `GL_ι(W(A)[1/p])`. -/
theorem mapsTo_wittFrobeniusGL_range {r : ℕ} : Set.MapsTo (wittFrobeniusGL p ι r A)
    (GeneralLinearGroup.map (n := ι) (algebraMap (𝕎 A) (Localization.Away (p : 𝕎 A)))).range
    (GeneralLinearGroup.map (n := ι)
      (algebraMap (𝕎 A) (Localization.Away (p : 𝕎 A)))).range := by
  rintro _ ⟨x, rfl⟩
  refine ⟨GeneralLinearGroup.map ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r) x, ?_⟩
  ext i j
  simp

/-- The lattices `g Λ₀` and `bσ(g Λ₀)` are in relative position `μ` if and only if the coset
`g GL_ι(W(A))` is an affine Deligne–Lusztig point for `b` and `p^μ`, that is
`g⁻¹ b σ(g) ∈ GL_ι(W(A)) p^μ GL_ι(W(A))`. -/
theorem hasRelativePosition_wittFrobeniusTwist_smul_standard_iff {r : ℕ}
    {b : GL ι (Localization.Away (p : 𝕎 A))} {μ : ι → ℤ} (g : GL ι (Localization.Away (p : 𝕎 A))) :
    HasRelativePosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A)) μ
        (g • standard (𝕎 A) (Localization.Away (p : 𝕎 A)) ι)
        (wittFrobeniusTwist r b (g • standard (𝕎 A) (Localization.Away (p : 𝕎 A)) ι)) ↔
      (g : GL ι (Localization.Away (p : 𝕎 A)) ⧸
          (GeneralLinearGroup.map (algebraMap (𝕎 A) (Localization.Away (p : 𝕎 A)))).range) ∈
        affineDeligneLusztigPoints (wittFrobeniusGL p ι r A)
          (GeneralLinearGroup.map (algebraMap (𝕎 A) (Localization.Away (p : 𝕎 A)))).range
          b (GeneralLinearGroup.diagonal fun i ↦
            (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 A))
              (p : 𝕎 A)).unit ^ μ i) := by
  rw [mk_mem_affineDeligneLusztigPoints_iff _ mapsTo_wittFrobeniusGL_range,
    MonoidHom.twistedConjugate_apply, wittFrobeniusTwist_smul_standard,
    hasRelativePosition_smul_standard_iff, mul_assoc]

/-- Replacing `b` by `h b σ(h')⁻¹` and `Λ` by `h' Λ` translates `bσ(Λ)` by `h`. For `h' = h` this
is the effect of `σ`-conjugation. -/
theorem wittFrobeniusTwist_mul_mul_inv_smul (r : ℕ)
    (b h h' : GL ι (Localization.Away (p : 𝕎 A)))
    (Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) :
    wittFrobeniusTwist r (h * b * (wittFrobeniusGL p ι r A h')⁻¹) (h' • Λ) =
      h • wittFrobeniusTwist r b Λ := by
  rw [wittFrobeniusTwist_smul, inv_mul_cancel_right, mul_smul, wittFrobeniusTwist]

/-- The Frobenius twist commutes with base change along `W(f)` for a ring map `f : A → A'`. -/
theorem awayNatCastBaseChange_wittFrobeniusTwist (r : ℕ) (f : A →+* A')
    (b : GL ι (Localization.Away (p : 𝕎 A)))
    (Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) :
    (wittFrobeniusTwist r b Λ).awayNatCastBaseChange (WittVector.map f) =
      wittFrobeniusTwist r
        (GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map f)) b)
        (Λ.awayNatCastBaseChange (WittVector.map f)) := by
  rw [wittFrobeniusTwist, wittFrobeniusTwist, awayNatCastBaseChange_GL_smul,
    ← awayNatCastBaseChange_comp, ← awayNatCastBaseChange_comp, WittVector.map_comp_frobenius_pow]

omit [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))] in
/-- The zeroth power of the Frobenius acts trivially on `GL_ι(W(A)[1/p])`. -/
@[simp]
theorem wittFrobeniusGL_zero : wittFrobeniusGL p ι 0 A = MonoidHom.id _ := by
  ext g i j
  simp [RingHom.one_def, Localization.awayNatCastMap_id]

omit [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))] in
/-- The action of `φ ^ (r + s)` on `GL_ι(W(A)[1/p])` is that of `φ ^ s` followed by that of
`φ ^ r`. -/
theorem wittFrobeniusGL_add (r s : ℕ) :
    wittFrobeniusGL p ι (r + s) A = (wittFrobeniusGL p ι r A).comp (wittFrobeniusGL p ι s A) := by
  ext g i j
  simp [pow_add, RingHom.mul_def, Localization.awayNatCastMap_comp]

omit [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))] in
/-- The `j`-th iterate of the action of `σ = φ ^ r` on `GL_ι(W(A)[1/p])` is the action of
`σ ^ j = φ ^ (r * j)`. -/
theorem iterate_wittFrobeniusGL (r j : ℕ) :
    (⇑(wittFrobeniusGL p ι r A))^[j] = wittFrobeniusGL p ι (r * j) A := by
  induction j with
  | zero => ext1 g; simp
  | succ j ih =>
    ext1 g
    rw [Function.iterate_succ_apply', ih, mul_add_one, add_comm, wittFrobeniusGL_add,
      MonoidHom.comp_apply]

/-- The Frobenius twist for `σ = φ ^ 0` is the translation by `b`. -/
@[simp]
theorem wittFrobeniusTwist_zero (b : GL ι (Localization.Away (p : 𝕎 A)))
    (Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) : wittFrobeniusTwist 0 b Λ = b • Λ := by
  rw [wittFrobeniusTwist_def, pow_zero, RingHom.one_def, awayNatCastBaseChange_id]

/-- **Composition of Frobenius twists.** For `σ = φ ^ r` and `τ = φ ^ s`, one has
`b σ(c τ(Λ)) = b σ(c) (σ τ)(Λ)`. -/
theorem wittFrobeniusTwist_wittFrobeniusTwist (r s : ℕ)
    (b c : GL ι (Localization.Away (p : 𝕎 A)))
    (Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) :
    wittFrobeniusTwist r b (wittFrobeniusTwist s c Λ) =
      wittFrobeniusTwist (r + s) (b * wittFrobeniusGL p ι r A c) Λ := by
  rw [wittFrobeniusTwist_def s, wittFrobeniusTwist_smul, ← awayNatCastBaseChange_comp,
    wittFrobeniusTwist_def, pow_add, RingHom.mul_def]

/-- Over a perfect ring with `p = 0`, the Frobenius twist `Λ ↦ bσ(Λ)` is a bijection on
lattices. -/
theorem wittFrobeniusTwist_bijective [PerfectRing A p] (hA : (p : A) = 0) (r : ℕ)
    (b : GL ι (Localization.Away (p : 𝕎 A))) :
    Function.Bijective (wittFrobeniusTwist r b) := by
  have hφ : Function.Bijective (WittVector.frobenius : 𝕎 A →+* 𝕎 A) := by
    obtain _ | _ := subsingleton_or_charP_of_natCast_eq_zero (Fact.out : p.Prime) hA
    · exact Function.bijective_of_subsingleton _
    · exact WittVector.frobenius_bijective p A
  have hφr : Function.Bijective ((WittVector.frobenius : 𝕎 A →+* 𝕎 A) ^ r : 𝕎 A →+* 𝕎 A) := by
    rw [RingHom.coe_pow]
    exact hφ.iterate r
  simpa only [Function.comp_def, ← wittFrobeniusTwist_def] using
    (MulAction.bijective (β := ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) b).comp (awayNatCastBaseChange_bijective _ hφr)

end FrobeniusTwist

/-- The Frobenius twist `Λ ↦ bσ(Λ)` neither creates nor destroys a bound on the relative position of
two lattices. -/
@[simp]
theorem hasWittRelativePositionLE_wittFrobeniusTwist_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Type u} [CommRing A]
    [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))] {μ : ι → ℤ} (r : ℕ)
    (b : GL ι (Localization.Away (p : 𝕎 A)))
    {Λ Λ' : ProjectiveLattice (WittVector p A) (Localization.Away (p : WittVector p A))
      (ι → Localization.Away (p : WittVector p A))} :
    HasWittRelativePositionLE μ (wittFrobeniusTwist r b Λ) (wittFrobeniusTwist r b Λ') ↔
      HasWittRelativePositionLE μ Λ Λ' := by
  rw [wittFrobeniusTwist_def, wittFrobeniusTwist_def, hasWittRelativePositionLE_smul_iff,
    hasWittRelativePositionLE_awayNatCastBaseChange_frobenius_pow_iff]

/-- The Frobenius twist `Λ ↦ bσ(Λ)` does not change the relative position of two lattices. -/
@[simp]
theorem hasWittRelativePosition_wittFrobeniusTwist_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Type u} [CommRing A]
    [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))] {μ : ι → ℤ} (r : ℕ)
    (b : GL ι (Localization.Away (p : 𝕎 A)))
    {Λ Λ' : ProjectiveLattice (WittVector p A) (Localization.Away (p : WittVector p A))
      (ι → Localization.Away (p : WittVector p A))} :
    HasWittRelativePosition μ (wittFrobeniusTwist r b Λ) (wittFrobeniusTwist r b Λ') ↔
      HasWittRelativePosition μ Λ Λ' := by
  rw [wittFrobeniusTwist_def, wittFrobeniusTwist_def, hasWittRelativePosition_smul_iff,
    hasWittRelativePosition_awayNatCastBaseChange_frobenius_pow_iff]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : Type u} [CommRing k]

/-- Base change along `k → S` commutes with the Frobenius `σ`. -/
@[simp]
theorem wittMapGL_wittFrobeniusGL (S : Type*) [CommRing S] [Algebra k S] (r : ℕ)
    (h : GL ι (Localization.Away (p : 𝕎 k))) :
    wittMapGL S (wittFrobeniusGL p ι r k h) = wittFrobeniusGL p ι r S (wittMapGL S h) := by
  simp only [wittMapGL_def, wittFrobeniusGL, ← GeneralLinearGroup.map_comp_apply,
    ← GeneralLinearGroup.map_comp, ← Localization.awayNatCastMap_comp,
    WittVector.map_comp_frobenius_pow]

/-- **Base change commutes with `σ`-conjugation.** The image of `g⁻¹ b σ(g)` under base change along
`k → S` is the `σ`-conjugate of the image of `b` by the image of `g`. -/
theorem twistedConjugate_wittMapGL (S : Type*) [CommRing S] [Algebra k S] (r : ℕ)
    (b g : GL ι (Localization.Away (p : 𝕎 k))) :
    (wittFrobeniusGL p ι r S).twistedConjugate (wittMapGL S b) (wittMapGL S g) =
      wittMapGL S ((wittFrobeniusGL p ι r k).twistedConjugate b g) :=
  (MonoidHom.map_twistedConjugate _ (MonoidHom.ext (wittMapGL_wittFrobeniusGL S r)) b g).symm

/-- The semilinear map `x ↦ b σ(x)` on the vectors over `W(S)[1/p]`, for a `k`-algebra `S`, a
matrix `b ∈ GL_ι(W(k)[1/p])` and `σ = φ ^ r`. -/
noncomputable def wittFrobeniusMulVec (r : ℕ) (b : GL ι (Localization.Away (p : 𝕎 k)))
    (S : Type*) [CommRing S] [Algebra k S] : (ι → Localization.Away (p : 𝕎 S))
      →ₛₗ[Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 S →+* 𝕎 S) ^ r)]
        (ι → Localization.Away (p : 𝕎 S)) :=
  (wittMapGL S b).val.mulVecSemilinear _

/-- The values of `x ↦ b σ(x)`. -/
theorem wittFrobeniusMulVec_apply (r : ℕ) (b : GL ι (Localization.Away (p : 𝕎 k)))
    (S : Type*) [CommRing S] [Algebra k S] (x : ι → Localization.Away (p : 𝕎 S)) :
    wittFrobeniusMulVec r b S x = (wittMapGL S b).val *ᵥ
      (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 S →+* 𝕎 S) ^ r) ∘ x) :=
  mulVecSemilinear_apply _ _ _

/-- Over an algebra `S`, the map `x ↦ b σ(x)` is the semilinear map of the image of `b`. -/
theorem wittFrobeniusMulVec_def (r : ℕ) (b : GL ι (Localization.Away (p : 𝕎 k)))
    (S : Type*) [CommRing S] [Algebra k S] :
    wittFrobeniusMulVec r b S = (wittMapGL S b).val.mulVecSemilinear
      (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 S →+* 𝕎 S) ^ r)) :=
  (rfl)

/-- Over `k` itself, the map `x ↦ b σ(x)` is the semilinear map of the matrix `b`. -/
@[simp]
theorem wittFrobeniusMulVec_self (r : ℕ) (b : GL ι (Localization.Away (p : 𝕎 k))) :
    wittFrobeniusMulVec r b k = b.val.mulVecSemilinear
      (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 k →+* 𝕎 k) ^ r)) := by
  rw [wittFrobeniusMulVec, wittMapGL_self]

/-- The map `x ↦ b σ(x)` over `T` only depends on the image of `b` over an intermediate algebra
`S`. -/
@[simp]
theorem wittFrobeniusMulVec_wittMapGL {S : Type*} [CommRing S] [Algebra k S] (r : ℕ)
    (b : GL ι (Localization.Away (p : 𝕎 k))) (T : Type*) [CommRing T] [Algebra k T] [Algebra S T]
    [IsScalarTower k S T] :
    wittFrobeniusMulVec r (wittMapGL S b) T = wittFrobeniusMulVec r b T := by
  rw [wittFrobeniusMulVec_def, wittMapGL_wittMapGL, ← wittFrobeniusMulVec_def]

/-- The map `x ↦ b σ(x)` is natural in the `k`-algebra. -/
theorem compLeft_wittFrobeniusMulVec {S T : Type*} [CommRing S] [CommRing T] [Algebra k S]
    [Algebra k T] (f : S →ₐ[k] T) (r : ℕ) (b : GL ι (Localization.Away (p : 𝕎 k)))
    (x : ι → Localization.Away (p : 𝕎 S)) :
    (Localization.awayNatCastMap p (WittVector.map (f : S →+* T))).compLeft ι
        (wittFrobeniusMulVec r b S x) =
      wittFrobeniusMulVec r b T
        ((Localization.awayNatCastMap p (WittVector.map (f : S →+* T))).compLeft ι x) := by
  rw [wittFrobeniusMulVec_apply, wittFrobeniusMulVec_apply, compLeft_wittMapGL_mulVec]
  exact congrArg _ (funext fun i ↦ WittVector.awayNatCastMap_map_frobenius_pow _ r (x i))

open scoped Kronecker in
/-- The map `X ↦ A σ(X) D⁻¹` on matrices is `x ↦ b σ(x)` on the vectors of their entries, for
`b = (D⁻¹)ᵀ ⊗ A`. -/
theorem wittFrobeniusMulVec_inverseTranspose_kronecker_vec {κ : Type*} [Fintype κ] [DecidableEq κ]
    (r : ℕ) (A : GL ι (Localization.Away (p : 𝕎 k))) (D : GL κ (Localization.Away (p : 𝕎 k)))
    (S : Type*) [CommRing S] [Algebra k S] (X : Matrix ι κ (Localization.Away (p : 𝕎 S))) :
    wittFrobeniusMulVec r
        (GeneralLinearGroup.kroneckerHom (GeneralLinearGroup.inverseTranspose D, A)) S (vec X) =
      vec ((wittMapGL S A).val * X.map (Localization.awayNatCastMap p
        ((WittVector.frobenius : 𝕎 S →+* 𝕎 S) ^ r)) * ((wittMapGL S D)⁻¹).val) := by
  have h : (wittMapGL S (GeneralLinearGroup.kroneckerHom (GeneralLinearGroup.inverseTranspose D, A))
      ).val = ((wittMapGL S D)⁻¹).valᵀ ⊗ₖ (wittMapGL S A).val := by
    simp only [wittMapGL_def, GeneralLinearGroup.map_kroneckerHom,
      GeneralLinearGroup.map_inverseTranspose, GeneralLinearGroup.coe_kroneckerHom,
      GeneralLinearGroup.coe_inverseTranspose]
  rw [wittFrobeniusMulVec_def, h, kronecker_mulVecSemilinear_vec, transpose_transpose]

/-- The lattice `bσ(Λ')` is contained in `Λ` exactly when `x ↦ b σ(x)` maps `Λ'` to `Λ`. -/
theorem wittFrobeniusTwist_le_iff [FaithfulSMul (𝕎 k) (Localization.Away (p : 𝕎 k))] {r : ℕ}
    {b : GL ι (Localization.Away (p : 𝕎 k))}
    {Λ Λ' : ProjectiveLattice (𝕎 k) (Localization.Away (p : 𝕎 k))
      (ι → Localization.Away (p : 𝕎 k))} :
    wittFrobeniusTwist r b Λ' ≤ Λ ↔ ∀ x ∈ Λ', wittFrobeniusMulVec r b k x ∈ Λ := by
  rw [← toSubmodule_le_toSubmodule, wittFrobeniusTwist, toSubmodule_GL_smul,
    Submodule.map_le_iff_le_comap, toSubmodule_awayNatCastBaseChange_le_iff]
  have h (x : ι → Localization.Away (p : 𝕎 k)) :
      (Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 k →+* 𝕎 k) ^ r)).compLeft ι x =
        Localization.awayNatCastMap p ((WittVector.frobenius : 𝕎 k →+* 𝕎 k) ^ r) ∘ x :=
    funext fun _ ↦ RingHom.compLeft_apply ..
  simp only [wittFrobeniusMulVec_self, mulVecSemilinear_apply, Submodule.mem_comap, mem_toSubmodule,
    LinearMap.restrictScalars_apply, mulVecLin_apply, h]

/-- If `b σ(Λ') ≤ Λ` over `k`, then `x ↦ b σ(x)` maps the base change of `Λ'` to that of `Λ`. -/
theorem wittFrobeniusMulVec_mem [FaithfulSMul (𝕎 k) (Localization.Away (p : 𝕎 k))] {r : ℕ}
    {b : GL ι (Localization.Away (p : 𝕎 k))}
    {Λ Λ' : ProjectiveLattice (𝕎 k) (Localization.Away (p : 𝕎 k))
      (ι → Localization.Away (p : 𝕎 k))} (hb : wittFrobeniusTwist r b Λ' ≤ Λ)
    {S : Type*} [CommRing S] [Algebra k S] [FaithfulSMul (𝕎 S) (Localization.Away (p : 𝕎 S))]
    {x : ι → Localization.Away (p : 𝕎 S)}
    (hx : x ∈ Λ'.awayNatCastBaseChange (WittVector.map (algebraMap k S))) :
    wittFrobeniusMulVec r b S x ∈ Λ.awayNatCastBaseChange (WittVector.map (algebraMap k S)) := by
  have h := awayNatCastBaseChange_mono (WittVector.map (algebraMap k S)) hb
  rw [awayNatCastBaseChange_wittFrobeniusTwist, wittFrobeniusTwist_le_iff, ← wittMapGL_def] at h
  rw [← wittFrobeniusMulVec_wittMapGL (S := S)]
  exact h x hx

variable {n r : ℕ} {b : GL (Fin n) (Localization.Away (p : WittVector p k))} {μ : Fin n → ℤ}
  {S T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}

/-- The Frobenius twist `Λ ↦ bσ(Λ)` commutes with maps of perfect `k`-algebras. -/
theorem map_wittFrobeniusTwist (f : S ⟶ T)
    (Λ : ProjectiveLattice (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj))
      (Fin n → Localization.Away (p : 𝕎 S.obj))) :
    (perfectAlgebraWittLatticeFunctor p n k).map f (wittFrobeniusTwist r (wittMapGL S.obj b) Λ) =
      wittFrobeniusTwist r (wittMapGL T.obj b)
        ((perfectAlgebraWittLatticeFunctor p n k).map f Λ) := by
  rw [perfectAlgebraWittLatticeFunctor_map_apply, perfectAlgebraWittLatticeFunctor_map_apply,
    awayNatCastBaseChange_wittFrobeniusTwist, map_wittMapGL]

variable (r b) in
/-- The endomorphism `Λ ↦ bσ(Λ)` of the Witt vector affine Grassmannian over perfect
`k`-algebras of characteristic `p`. -/
noncomputable def wittFrobeniusTwistHom :
    perfectAlgebraWittLatticeFunctor.{u, w} p n k ⟶ perfectAlgebraWittLatticeFunctor p n k where
  app S := ↾fun Λ ↦ wittFrobeniusTwist r (wittMapGL S.obj b) Λ
  naturality S T f := by
    apply ConcreteCategory.hom_ext
    intro Λ
    simp only [ConcreteCategory.comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
    exact (map_wittFrobeniusTwist f Λ).symm

/-- The component of `TauCeti.ADLV.wittFrobeniusTwistHom` at `S` sends `Λ` to `bσ(Λ)`. -/
@[simp]
theorem wittFrobeniusTwistHom_app : (wittFrobeniusTwistHom r b).app S =
    ↾fun Λ ↦ wittFrobeniusTwist r (wittMapGL S.obj b) Λ :=
  (rfl)

/-- The Frobenius twist `Λ ↦ bσ(Λ)` is an automorphism of the Witt vector affine Grassmannian on
perfect `k`-algebras of characteristic `p`. -/
instance : IsIso (wittFrobeniusTwistHom.{w, u} r b) := by
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun S ↦ (isIso_iff_bijective _).mpr ?_
  have := S.property.perfectRing
  rw [wittFrobeniusTwistHom_app]
  exact wittFrobeniusTwist_bijective S.property.natCast_eq_zero r (wittMapGL S.obj b)

/-- The component of `TauCeti.ADLV.wittFrobeniusTwistHom` at `S`, applied to a lattice. -/
theorem wittFrobeniusTwistHom_app_apply (Λ : (perfectAlgebraWittLatticeFunctor p n k).obj S) :
    (wittFrobeniusTwistHom r b).app S Λ = wittFrobeniusTwist r (wittMapGL S.obj b) Λ :=
  (rfl)

/-- The translations by `h'` and `h` intertwine the Frobenius twists by `b` and by
`h b σ(h')⁻¹`. -/
@[reassoc]
theorem wittTranslateHom_comp_wittFrobeniusTwistHom
    (h h' b : GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    wittTranslateHom.{w} h' ≫
        wittFrobeniusTwistHom r (h * b * (wittFrobeniusGL p (Fin n) r k h')⁻¹) =
      wittFrobeniusTwistHom r b ≫ wittTranslateHom h := by
  refine NatTrans.ext (funext fun S ↦ ConcreteCategory.hom_ext _ _ fun Λ ↦ ?_)
  simp [wittFrobeniusTwist_mul_mul_inv_smul]

variable (r b μ) in
/-- The bounded spherical locus `X_{≤μ}(b)`: the lattices `Λ` such that the relative position of
`Λ` and `bσ(Λ)` at every perfect field point is majorized by `μ`. -/
noncomputable def wittBoundedSphericalLocus :
    Subfunctor (perfectAlgebraWittLatticeFunctor.{u, w} p n k) :=
  wittRelativePositionLELocus (fun _ : Unit ↦ μ) (fun _ ↦ 𝟙 _) fun _ ↦ wittFrobeniusTwistHom r b

variable (r b μ) in
/-- The exact spherical locus `X_μ(b)`: the lattices `Λ` such that the relative position of `Λ` and
`bσ(Λ)` at every perfect field point is `μ` up to reordering. -/
noncomputable def wittSphericalLocus :
    Subfunctor (perfectAlgebraWittLatticeFunctor.{u, w} p n k) :=
  wittRelativePositionLocus (fun _ : Unit ↦ μ) (fun _ ↦ 𝟙 _) fun _ ↦ wittFrobeniusTwistHom r b

variable {Λ : ProjectiveLattice (WittVector p S.obj) (Localization.Away (p : WittVector p S.obj))
  (Fin n → Localization.Away (p : WittVector p S.obj))}

/-- A lattice lies in `X_{≤μ}(b)` when `Λ` and `bσ(Λ)` are in relative position at most `μ` at every
perfect field point. -/
@[simp]
theorem mem_wittBoundedSphericalLocus : Λ ∈ (wittBoundedSphericalLocus r b μ).obj S ↔
    HasWittRelativePositionLE μ Λ (wittFrobeniusTwist r (wittMapGL S.obj b) Λ) := by
  rw [wittBoundedSphericalLocus, mem_wittRelativePositionLELocus, forall_const,
    wittFrobeniusTwistHom_app_apply, NatTrans.id_app, ConcreteCategory.id_apply]

/-- A lattice lies in `X_μ(b)` when `Λ` and `bσ(Λ)` are in relative position `μ` at every perfect
field point. -/
@[simp]
theorem mem_wittSphericalLocus : Λ ∈ (wittSphericalLocus r b μ).obj S ↔
    HasWittRelativePosition μ Λ (wittFrobeniusTwist r (wittMapGL S.obj b) Λ) := by
  rw [wittSphericalLocus, mem_wittRelativePositionLocus, forall_const,
    wittFrobeniusTwistHom_app_apply, NatTrans.id_app, ConcreteCategory.id_apply]

/-- The exact spherical locus `X_μ(b)` is contained in the bounded locus `X_{≤μ}(b)`. -/
theorem wittSphericalLocus_le_wittBoundedSphericalLocus :
    wittSphericalLocus.{w, u} r b μ ≤ wittBoundedSphericalLocus r b μ :=
  wittRelativePositionLocus_le_wittRelativePositionLELocus

/-- `X_{≤μ}(b) ⊆ X_{≤μ'}(b)` when `μ` is majorized by `μ'`. -/
theorem wittBoundedSphericalLocus_mono {μ' : Fin n → ℤ} (h : Majorizes μ μ') :
    wittBoundedSphericalLocus.{w, u} r b μ ≤ wittBoundedSphericalLocus r b μ' :=
  fun _ _ hΛ ↦ mem_wittBoundedSphericalLocus.mpr ((mem_wittBoundedSphericalLocus.mp hΛ).mono h)

/-- The bounded spherical locus only depends on `μ` up to permutation. -/
@[simp]
theorem wittBoundedSphericalLocus_comp_perm (σ : Equiv.Perm (Fin n)) :
    wittBoundedSphericalLocus.{w, u} r b (μ ∘ σ) = wittBoundedSphericalLocus r b μ := by
  ext S Λ
  rw [mem_wittBoundedSphericalLocus, mem_wittBoundedSphericalLocus,
    hasWittRelativePositionLE_comp_perm_iff]

/-- The exact spherical locus only depends on `μ` up to permutation. -/
@[simp]
theorem wittSphericalLocus_comp_perm (σ : Equiv.Perm (Fin n)) :
    wittSphericalLocus.{w, u} r b (μ ∘ σ) = wittSphericalLocus r b μ := by
  ext S Λ
  rw [mem_wittSphericalLocus, mem_wittSphericalLocus, hasWittRelativePosition_comp_perm_iff]

/-- **Central shift** for the bounded spherical locus: replacing `b` by `p ^ c b` and `μ` by
`μ + (c, …, c)` does not change `X_{≤μ}(b)`. -/
theorem wittBoundedSphericalLocus_scalar_mul (c : ℤ) :
    wittBoundedSphericalLocus.{w, u} r (GeneralLinearGroup.scalar (Fin n)
      ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 k))
        (p : 𝕎 k)).unit ^ c) * b) (fun i ↦ μ i + c) = wittBoundedSphericalLocus r b μ := by
  ext S Λ
  rw [mem_wittBoundedSphericalLocus, mem_wittBoundedSphericalLocus,
    map_mul, wittMapGL_scalar_zpow, wittFrobeniusTwist_mul,
    hasWittRelativePositionLE_scalar_smul_iff]

/-- **Central shift** for the exact spherical locus: replacing `b` by `p ^ c b` and `μ` by
`μ + (c, …, c)` does not change `X_μ(b)`. -/
theorem wittSphericalLocus_scalar_mul (c : ℤ) :
    wittSphericalLocus.{w, u} r (GeneralLinearGroup.scalar (Fin n)
      ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 k))
        (p : 𝕎 k)).unit ^ c) * b) (fun i ↦ μ i + c) = wittSphericalLocus r b μ := by
  ext S Λ
  rw [mem_wittSphericalLocus, mem_wittSphericalLocus,
    map_mul, wittMapGL_scalar_zpow, wittFrobeniusTwist_mul,
    hasWittRelativePosition_scalar_smul_iff]

/-- Over a nonzero ring, a lattice lies in `X_μ(b)` and in `X_ν(b)` only if `μ` is a permutation of
`ν`: the exact spherical loci for different dominant cocharacters are disjoint. -/
theorem exists_perm_of_mem_wittSphericalLocus [Nontrivial S.obj] {ν : Fin n → ℤ}
    (hμ : Λ ∈ (wittSphericalLocus r b μ).obj S) (hν : Λ ∈ (wittSphericalLocus r b ν).obj S) :
    ∃ σ : Equiv.Perm (Fin n), μ = ν ∘ σ :=
  (mem_wittSphericalLocus.mp hμ).exists_perm (mem_wittSphericalLocus.mp hν)
    (CommAlgCat.isPerfectFpAlgebra_iff.mp S.property).2

/-- Over the zero ring the exact spherical locus contains every lattice. -/
theorem wittSphericalLocus_obj_eq_univ_of_subsingleton [Subsingleton S.obj] :
    (wittSphericalLocus r b μ).obj S = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦
    mem_wittSphericalLocus.mpr (hasWittRelativePosition_of_subsingleton _ _ _)

/-- Over the zero ring the bounded spherical locus contains every lattice. -/
theorem wittBoundedSphericalLocus_obj_eq_univ_of_subsingleton [Subsingleton S.obj] :
    (wittBoundedSphericalLocus r b μ).obj S = Set.univ :=
  Set.eq_univ_of_univ_subset (wittSphericalLocus_obj_eq_univ_of_subsingleton.ge.trans
    (wittSphericalLocus_le_wittBoundedSphericalLocus S))

/-- For `GL_1 = G_m` (and `GL_0`) the bounded and exact spherical loci agree. -/
theorem wittBoundedSphericalLocus_eq_wittSphericalLocus_of_subsingleton [Subsingleton (Fin n)] :
    wittBoundedSphericalLocus.{w, u} r b μ = wittSphericalLocus r b μ := by
  ext S Λ
  rw [mem_wittBoundedSphericalLocus, mem_wittSphericalLocus,
    hasWittRelativePositionLE_iff_of_subsingleton]

/-- The exact locus for `μ = 0` consists of the lattices fixed by `bσ`. -/
theorem mem_wittSphericalLocus_zero_iff :
    Λ ∈ (wittSphericalLocus r b 0).obj S ↔ wittFrobeniusTwist r (wittMapGL S.obj b) Λ = Λ := by
  obtain ⟨_, hS⟩ := CommAlgCat.isPerfectFpAlgebra_iff.mp S.property
  rw [mem_wittSphericalLocus, hasWittRelativePosition_zero_iff hS, eq_comm]

/-- For `b = p^ν` diagonal, `bσ` sends the standard lattice to the diagonal lattice `p^ν Λ₀`. -/
theorem wittFrobeniusTwist_wittMapGL_diagGL_standard (S : Type*) [CommRing S] [Algebra k S]
    [FaithfulSMul (𝕎 S) (Localization.Away (p : 𝕎 S))] (r : ℕ) (ν : ι → ℤ) :
    wittFrobeniusTwist r (wittMapGL S (GeneralLinearGroup.diagonal fun i ↦
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 k))
        (p : 𝕎 k)).unit ^ ν i)) (standard (𝕎 S) (Localization.Away (p : 𝕎 S)) ι) =
      diagonal ν (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 S)) := by
  rw [wittFrobeniusTwist, awayNatCastBaseChange_standard, wittMapGL_def, map_diagGL,
    ← diagGL_smul_standard]
  simp only [map_zpow, Localization.unitsMap_awayNatCastMap_unit _ _ _
    (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 S))]

/-- For `b = p^ν` and `S` nonzero, the standard lattice lies in `X_{≤μ}(b)` exactly when `ν` is
majorized by `μ`. -/
theorem standard_mem_wittBoundedSphericalLocus_diagGL_iff [Nontrivial S.obj] {ν : Fin n → ℤ} :
    standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin n) ∈
        (wittBoundedSphericalLocus r (GeneralLinearGroup.diagonal fun i ↦
          (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 k))
            (p : 𝕎 k)).unit ^ ν i) μ).obj S ↔ Majorizes ν μ := by
  rw [mem_wittBoundedSphericalLocus, wittFrobeniusTwist_wittMapGL_diagGL_standard,
    hasWittRelativePositionLE_standard_diagonal_iff
      (CommAlgCat.isPerfectFpAlgebra_iff.mp S.property).2]

/-- For `b = p^ν` and `S` nonzero, the standard lattice lies in `X_μ(b)` exactly when `ν` is a
permutation of `μ`. -/
theorem standard_mem_wittSphericalLocus_diagGL_iff [Nontrivial S.obj] {ν : Fin n → ℤ} :
    standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin n) ∈
        (wittSphericalLocus r (GeneralLinearGroup.diagonal fun i ↦
          (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 k))
            (p : 𝕎 k)).unit ^ ν i) μ).obj S ↔ ∃ σ : Equiv.Perm (Fin n), ν = μ ∘ σ := by
  rw [mem_wittSphericalLocus, wittFrobeniusTwist_wittMapGL_diagGL_standard,
    hasWittRelativePosition_standard_diagonal_iff
      (CommAlgCat.isPerfectFpAlgebra_iff.mp S.property).2]

/-- The bounded spherical locus is closed in the affine Grassmannian: for each point `Λ` over `S`
there is an ideal `I` of `S` such that the base change of `Λ` along `f : S → T` lies in
`X_{≤μ}(b)` if and only if `f` kills `I`. -/
theorem exists_ideal_map_mem_wittBoundedSphericalLocus_iff (r : ℕ)
    (b : GL (Fin n) (Localization.Away (p : 𝕎 k))) (μ : Fin n → ℤ)
    (Λ : ProjectiveLattice (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj))
      (Fin n → Localization.Away (p : 𝕎 S.obj))) :
    ∃ I : Ideal S.obj, ∀ {T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}
      (f : S ⟶ T), (perfectAlgebraWittLatticeFunctor p n k).map f Λ ∈
        (wittBoundedSphericalLocus r b μ).obj T ↔
          I ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) :=
  exists_ideal_map_mem_wittRelativePositionLELocus_iff (fun _ : Unit ↦ μ) (fun _ ↦ 𝟙 _)
    (fun _ ↦ wittFrobeniusTwistHom r b) Λ

/-- The exact spherical locus is open in the bounded one: for each point `Λ` over `S` there is an
ideal `J` of `S` such that the base change of `Λ` along `f : S → T` lies in `X_μ(b)` if and only
if it lies in `X_{≤μ}(b)` and `J` generates the unit ideal of `T`. -/
theorem exists_ideal_map_mem_wittSphericalLocus_iff (r : ℕ)
    (b : GL (Fin n) (Localization.Away (p : 𝕎 k))) (μ : Fin n → ℤ)
    (Λ : ProjectiveLattice (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj))
      (Fin n → Localization.Away (p : 𝕎 S.obj))) :
    ∃ J : Ideal S.obj, ∀ {T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}
      (f : S ⟶ T), (perfectAlgebraWittLatticeFunctor p n k).map f Λ ∈
        (wittSphericalLocus r b μ).obj T ↔ (perfectAlgebraWittLatticeFunctor p n k).map f Λ ∈
          (wittBoundedSphericalLocus r b μ).obj T ∧
            J.map (f.hom.hom : S.obj →+* T.obj) = ⊤ :=
  exists_ideal_map_mem_wittRelativePositionLocus_iff (fun _ : Unit ↦ μ) (fun _ ↦ 𝟙 _)
    (fun _ ↦ wittFrobeniusTwistHom r b) Λ

/-- The inclusion of `X_{≤μ}(b)` into the lattice functor is a fieldwise embedding: whether a
lattice over a perfect field lies in `X_{≤μ}(b)` can be tested over any perfect extension field. -/
theorem isFieldwiseEmbedding_wittBoundedSphericalLocus_ι
    (b : GL (Fin n) (Localization.Away (p : 𝕎 k))) (μ : Fin n → ℤ) :
    IsFieldwiseEmbedding (wittBoundedSphericalLocus.{w, u} r b μ).ι :=
  isFieldwiseEmbedding_ι_of_exists_ideal fun Λ ↦ by
    obtain ⟨I, hI⟩ := exists_ideal_map_mem_wittBoundedSphericalLocus_iff r b μ Λ
    exact ⟨I, ⊤, fun φ ↦ by rw [hI φ, Ideal.map_top, and_iff_left rfl]⟩

/-- The inclusion of `X_μ(b)` into the lattice functor is a fieldwise embedding: whether a lattice
over a perfect field lies in `X_μ(b)` can be tested over any perfect extension field. -/
theorem isFieldwiseEmbedding_wittSphericalLocus_ι
    (b : GL (Fin n) (Localization.Away (p : 𝕎 k))) (μ : Fin n → ℤ) :
    IsFieldwiseEmbedding (wittSphericalLocus.{w, u} r b μ).ι :=
  isFieldwiseEmbedding_wittRelativePositionLocus_ι _ _ _

/-- Changing `b` to its `σ`-conjugate `h b σ(h)⁻¹` translates `X_{≤μ}(b)` by `h`. -/
theorem smul_mem_wittBoundedSphericalLocus_twistedConj_iff
    (h : GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    wittMapGL S.obj h • Λ ∈
        (wittBoundedSphericalLocus r (h * b * (wittFrobeniusGL p (Fin n) r k h)⁻¹) μ).obj S ↔
      Λ ∈ (wittBoundedSphericalLocus r b μ).obj S := by
  rw [mem_wittBoundedSphericalLocus, mem_wittBoundedSphericalLocus, map_mul, map_mul, map_inv,
    wittMapGL_wittFrobeniusGL, wittFrobeniusTwist_mul_mul_inv_smul,
    hasWittRelativePositionLE_smul_iff]

/-- Changing `b` to its `σ`-conjugate `h b σ(h)⁻¹` translates `X_μ(b)` by `h`. -/
theorem smul_mem_wittSphericalLocus_twistedConj_iff
    (h : GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    wittMapGL S.obj h • Λ ∈
        (wittSphericalLocus r (h * b * (wittFrobeniusGL p (Fin n) r k h)⁻¹) μ).obj S ↔
      Λ ∈ (wittSphericalLocus r b μ).obj S := by
  rw [mem_wittSphericalLocus, mem_wittSphericalLocus, map_mul, map_mul, map_inv,
    wittMapGL_wittFrobeniusGL, wittFrobeniusTwist_mul_mul_inv_smul,
    hasWittRelativePosition_smul_iff]

section Field

variable {K : Type w} [Field K] [CharP K p] [PerfectRing K p] [Algebra k K]
  {hK : CommAlgCat.isPerfectFpAlgebra p (CommAlgCat.of k K)}

/-- On a perfect field point, membership in `X_{≤μ}(b)` is the relative position bound for
`Λ` and `bσ(Λ)` over the discrete valuation ring `W(K)`. -/
theorem mem_wittBoundedSphericalLocus_field_iff
    {Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin n → Localization.Away (p : 𝕎 K))} :
    Λ ∈ (wittBoundedSphericalLocus r b μ).obj ⟨CommAlgCat.of k K, hK⟩ ↔
      HasRelativePositionLE (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) μ Λ
        (wittFrobeniusTwist r (wittMapGL K b) Λ) :=
  mem_wittBoundedSphericalLocus.trans hasWittRelativePositionLE_iff_hasRelativePositionLE

/-- On a perfect field point, membership in `X_μ(b)` is the relative position `μ` of `Λ` and
`bσ(Λ)` over the discrete valuation ring `W(K)`. -/
theorem mem_wittSphericalLocus_field_iff
    {Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin n → Localization.Away (p : 𝕎 K))} :
    Λ ∈ (wittSphericalLocus r b μ).obj ⟨CommAlgCat.of k K, hK⟩ ↔
      HasRelativePosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) μ Λ
        (wittFrobeniusTwist r (wittMapGL K b) Λ) :=
  mem_wittSphericalLocus.trans hasWittRelativePosition_iff_hasRelativePosition

/-- On a perfect field point, `X_{≤μ}(b)` is the union of the exact loci `X_ν(b)` over the `ν`
majorized by `μ`. By `TauCeti.ADLV.smul_standard_mem_wittSphericalLocus_iff` these are the lattices
`g Λ₀` with `g⁻¹ b σ(g)` in the union of the double cosets `GL_n(W(K)) p^ν GL_n(W(K))`. -/
theorem wittBoundedSphericalLocus_obj_field_eq_biUnion :
    (wittBoundedSphericalLocus r b μ).obj ⟨CommAlgCat.of k K, hK⟩ =
      ⋃ (ν : Fin n → ℤ) (_ : Majorizes ν μ),
        (wittSphericalLocus r b ν).obj ⟨CommAlgCat.of k K, hK⟩ := by
  refine Set.ext fun (Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
    (Fin n → Localization.Away (p : 𝕎 K))) ↦ ?_
  rw [mem_wittBoundedSphericalLocus_field_iff, hasRelativePositionLE_iff]
  simp only [Set.mem_iUnion, exists_prop]
  exact exists_congr fun ν ↦ and_comm.trans
    (and_congr_right fun _ ↦ mem_wittSphericalLocus_field_iff.symm)

/-- On a perfect field point, the lattice `g Λ₀` lies in `X_μ(b)` if and only if the coset
`g GL_n(W(K))` is an affine Deligne–Lusztig point for `b` and `p^μ`, that is
`g⁻¹ b σ(g) ∈ GL_n(W(K)) p^μ GL_n(W(K))`. -/
theorem smul_standard_mem_wittSphericalLocus_iff
    (g : GL (Fin n) (Localization.Away (p : 𝕎 K))) :
    (g • standard (𝕎 K) (Localization.Away (p : 𝕎 K)) (Fin n) :
        (perfectAlgebraWittLatticeFunctor p n k).obj ⟨CommAlgCat.of k K, hK⟩) ∈
        (wittSphericalLocus r b μ).obj ⟨CommAlgCat.of k K, hK⟩ ↔
      (g : GL (Fin n) (Localization.Away (p : 𝕎 K)) ⧸
          (GeneralLinearGroup.map (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K)))).range) ∈
        affineDeligneLusztigPoints (wittFrobeniusGL p (Fin n) r K)
          (GeneralLinearGroup.map (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K)))).range
          (wittMapGL K b) (GeneralLinearGroup.diagonal fun i ↦
            (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K))
              (p : 𝕎 K)).unit ^ μ i) := by
  rw [mem_wittSphericalLocus_field_iff, hasRelativePosition_wittFrobeniusTwist_smul_standard_iff]

/-- A perfect field point of `X_{≤μ}(b)` forces `det b` to be a unit of `W(K)` times
`p ^ (∑ i, μ i)`. -/
theorem exists_det_wittMapGL_eq_of_mem_wittBoundedSphericalLocus
    {Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin n → Localization.Away (p : 𝕎 K))}
    (hΛ : Λ ∈ (wittBoundedSphericalLocus r b μ).obj ⟨CommAlgCat.of k K, hK⟩) :
    ∃ u : (𝕎 K)ˣ, GeneralLinearGroup.det (wittMapGL K b) =
      Units.map (algebraMap (𝕎 K) (Localization.Away (p : 𝕎 K))) u *
        (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K))
          (p : 𝕎 K)).unit ^ ∑ i, μ i := by
  obtain ⟨a, ha, haμ⟩ :=
    hasRelativePositionLE_iff.mp (mem_wittBoundedSphericalLocus_field_iff.mp hΛ)
  obtain ⟨c, hc⟩ := exists_hasRelativePosition
    (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))
    (standard (𝕎 K) (Localization.Away (p : 𝕎 K)) (Fin n)) Λ (WittVector.irreducible p)
  obtain ⟨g, rfl⟩ := exists_GL_smul_standard_eq (Submonoid.powers (p : 𝕎 K)) Λ
  -- `det g = v pᶜ` and `det (b σ(g)) = u pᵃ det g`, with `σ(det g) = σ(v) pᶜ`.
  have hc : HasRelativePosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) c
      ((1 : GL (Fin n) (Localization.Away (p : 𝕎 K))) •
        standard (𝕎 K) (Localization.Away (p : 𝕎 K)) (Fin n))
      (g • standard (𝕎 K) (Localization.Away (p : 𝕎 K)) (Fin n)) := by
    rwa [one_smul]
  obtain ⟨v, hv⟩ := hc.exists_det_eq
  rw [wittFrobeniusTwist_smul_standard] at ha
  obtain ⟨u, hu⟩ := ha.exists_det_eq
  rw [map_one, mul_one] at hv
  refine ⟨u * v * (Units.map
    (((WittVector.frobenius : 𝕎 K →+* 𝕎 K) ^ r : 𝕎 K →+* 𝕎 K) : 𝕎 K →* 𝕎 K) v)⁻¹, ?_⟩
  simp only [map_mul, det_wittFrobeniusGL, hv, map_zpow,
    Localization.unitsMap_awayNatCastMap_algebraMap,
    Localization.unitsMap_awayNatCastMap_unit _ _ _
      (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))] at hu
  -- What remains is a cancellation, stated in an abstract commutative group to keep `simp` fast.
  have key {G : Type w} [CommGroup G] {d x y z P Q : G} (h : d * (z * Q) = x * P * (y * Q)) :
      d = x * y * z⁻¹ * P := by
    rw [eq_mul_inv_of_mul_eq h]
    simp [mul_comm, mul_left_comm, mul_assoc]
  rw [map_mul, map_mul, map_inv, ← haμ.sum]
  exact key hu

end Field

end TauCeti.ADLV
