/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
public import TauCeti.NumberTheory.SecondMoment.Filling
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.GeneralLinearGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL

/-!
# The filling group package

Fix filling data `S : TauCeti.SecondMoment.Filling E ϱ κ μ μq` and a distinguished index
`k₀ : κ`. The space `V = (ϱ hyperbolic planes) ⊕ X₀ ⊕ Ez`, with `X₀ = E^κ`, carries two
bases: the standard basis, in which the Gram matrix is `splitGram ϱ (middleGram N)`, and the
lattice basis, in which `x_{k₀}` is replaced by `x_{k₀}/(star π) + z/N`. This file builds the
group-theoretic package of the second-moment section in the lattice basis: the unitary
groups in both bases and the change of basis between them, the stabiliser `K` of the
standard lattice and its reduction at the chosen places, the principal level `K(M)`, and
the maps from the rational and `U(X₀)` points. At the infinite places it builds the
diagonal rescaling by the scales `κ_v^(ϱ−a)/√N` and the resulting map to `G₁`.

Unlike the source's shape, `TauCeti.SecondMoment.Filling` does not carry the index `k₀`
as data, so `k₀` is an explicit parameter throughout. The maps `ratToFin` and `ratToInf`
are defined directly from the rational points; the source routes them through the unitary
group over the full adele ring, which in the source is a product ring, while here the
archimedean and finite components are taken separately.

## Main definitions

* `TauCeti.SecondMoment.latticeMiddleGram`: the Gram matrix of `X₀ ⊕ Ez` in the lattice
  basis.
* `TauCeti.SecondMoment.besselLatticeBasis`: the change-of-basis matrix to the lattice
  basis, with `TauCeti.SecondMoment.gram_besselLatticeBasis` its Gram identity.
* `TauCeti.SecondMoment.Filling.G`, `TauCeti.SecondMoment.Filling.GFin`: the unitary
  groups of `V` over a star ring, in the standard and lattice bases.
* `TauCeti.SecondMoment.Filling.latticeStabilizer`: the stabiliser `K` of the standard
  lattice.
* `TauCeti.SecondMoment.Filling.reduction`, `TauCeti.SecondMoment.Filling.principalLevel`,
  `TauCeti.SecondMoment.Filling.reducedImage`: reduction at the chosen places, the
  principal level `K(M)`, and reduced images of subgroups.
* `TauCeti.SecondMoment.Filling.inclHFin`: the inclusion `ι` of `U(X₀)(𝔸_f)`.
* `TauCeti.SecondMoment.Filling.frameProducts`, `TauCeti.SecondMoment.Filling.termDisc`:
  the frame Gram matrix `Z(γ)` and the discriminant quantity `termDisc γ`.
* `TauCeti.SecondMoment.Filling.basisScale`, `TauCeti.SecondMoment.Filling.basisScaleGL`:
  the scales at an infinite place and the diagonal matrix they form.
* `TauCeti.SecondMoment.Filling.ratToFin`, `TauCeti.SecondMoment.Filling.ratToInf`: the
  rational points in the lattice basis at the finite places, and rescaled in `G₁` at the
  infinite places.

## References

* Adapted from `New.Filling.G`, `New.Filling.GFin`, `New.Filling.latticeStabilizer`,
  `New.Filling.reduction`, `New.Filling.principalLevel`, `New.Filling.reducedImage`,
  `New.Filling.toLatticeBasis`, `New.Filling.inclHFin`, `New.Filling.basisScale`,
  `New.Filling.basisScaleGL`, `New.Filling.ratToInf` and `New.Filling.ratToFin` in
  `grh-lean` (revision `72fead1`, `grh/src/New/Spanning/Unfolding/Setup.lean`, Apache 2.0,
  Copyright 2026 Anthropic PBC); from `New.besselLatticeBasis`,
  `New.gram_besselLatticeBasis` and `New.frameDisc` in the same revision
  (`grh/src/New/Spanning/Bessel/Basic.lean`); and from `New.Filling.scaleAt` and
  `New.leadingMinor` in the same revision (`grh/src/Lib/General/Groups/BesselGroups.lean`).
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.IsCMField
open IsLocalRing Matrix MeasureTheory
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti.SecondMoment

section ScaleAt

variable (κ : Type*) [DecidableEq κ] (k₀ : κ) {R : Type*} [CommRing R]

/-- The diagonal matrix with `a` at `k₀` and `1` elsewhere. -/
def scaleAt (a : R) : Matrix κ κ R :=
  Matrix.diagonal (fun i ↦ if i = k₀ then a else 1)

/-- The Gram matrix of `X₀ ⊕ Ez` in the lattice basis: `x_{k₀}` is isotropic, pairs with
`z` to `-1`, and `z` has square `-N`. -/
def latticeMiddleGram (N : R) : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R :=
  let c : Matrix κ Unit R := Matrix.of fun i _ ↦ if i = k₀ then -1 else 0
  Matrix.fromBlocks (scaleAt κ k₀ (0 : R)) c cᵀ (Matrix.of fun _ _ ↦ -N)

end ScaleAt

section BlockHelpers

variable (κ : Type*) [Fintype κ] [DecidableEq κ] (k₀ : κ) {R : Type*} [CommRing R]

/-- A block matrix whose lower-right block is a `2 × 2` block matrix with lower-right entry
`1` multiplies as its lower-right blocks do. -/
theorem fromBlocks_one_mul_eq_one (ϱ : ℕ) {X Y : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}
    (hXY : X * Y = 1) :
    Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks X 0 0 1) *
        Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks Y 0 0 1) =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) := by
  simp [Matrix.fromBlocks_multiply, hXY]

/-- The product of two block matrices built from `scaleAt` blocks is `1` when the diagonal
entries are inverse and the lower-left entries cancel. -/
theorem fromBlocks_scaleAt_mul_eq_one {a a' c c' : R} (ha : a * a' = 1)
    (hc : c * a' + c' = 0) :
    Matrix.fromBlocks (scaleAt κ k₀ a) 0
        (Matrix.of fun (_ : Unit) (j : κ) ↦ if j = k₀ then c else 0)
        (1 : Matrix Unit Unit R) *
      Matrix.fromBlocks (scaleAt κ k₀ a') 0
        (Matrix.of fun (_ : Unit) (j : κ) ↦ if j = k₀ then c' else 0)
        (1 : Matrix Unit Unit R) = 1 := by
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1 <;> ext i j <;>
    simp [Matrix.mul_apply, scaleAt, Matrix.diagonal_apply, Matrix.one_apply] <;> grind

end BlockHelpers

section InclusionMatrix

variable (κ : Type*) [DecidableEq κ] (k₀ : κ) {R : Type*} [CommRing R] [StarRing R]

/-- The matrix of the inclusion `X₀ → X₀ ⊕ Ez` in the lattice basis: its columns are the
`x_i`, with `x_{k₀}` replaced by `x_{k₀} - z/π`. -/
def middleInclusionMatrix (p : Rˣ) : Matrix (κ ⊕ Unit) κ R :=
  Matrix.fromRows (scaleAt κ k₀ (star (p : R)))
    (Matrix.of fun _ j ↦ if j = k₀ then -((p⁻¹ : Rˣ) : R) else 0)

/-- The columns of the lattice basis, read off from the middle inclusion matrix. -/
theorem fromCols_middleInclusionMatrix (p : Rˣ) :
    Matrix.fromCols (middleInclusionMatrix κ k₀ p) (Matrix.fromRows 0 (1 : Matrix Unit Unit R)) =
      Matrix.fromBlocks (scaleAt κ k₀ (star (p : R))) 0
        (Matrix.of fun (_ : Unit) (j : κ) ↦ if j = k₀ then -((p⁻¹ : Rˣ) : R) else 0)
        (1 : Matrix Unit Unit R) := by
  ext (i | i) (j | j) <;> simp [middleInclusionMatrix, scaleAt]

end InclusionMatrix

section LatticeBasis

variable (κ : Type*) [Fintype κ] [DecidableEq κ] (k₀ : κ) {R : Type*} [CommRing R] [StarRing R]

/-- The invertible matrix whose columns are the lattice basis: `e_a`, `x_i` for `i ≠ k₀`,
`x_{k₀}/(star π) + z/N`, `z`, `e*_a`. -/
def besselLatticeBasis (ϱ : ℕ) (p : Rˣ) : GL (BesselIndex ϱ κ) R where
  val :=
    Matrix.fromBlocks 1 0 0
      (Matrix.fromBlocks
        (Matrix.fromBlocks (scaleAt κ k₀ (star ((p⁻¹ : Rˣ) : R))) 0
          (Matrix.of fun _ j ↦ if j = k₀ then (((p * star p)⁻¹ : Rˣ) : R) else 0) 1)
        0 0 1)
  inv := Matrix.fromBlocks 1 0 0
    (Matrix.fromBlocks
      (Matrix.fromCols (middleInclusionMatrix κ k₀ p) (Matrix.fromRows 0 1)) 0 0 1)
  val_inv := by
    rw [fromCols_middleInclusionMatrix]
    refine fromBlocks_one_mul_eq_one κ ϱ (fromBlocks_scaleAt_mul_eq_one κ k₀ ?_ ?_)
    · simp [← star_mul]
    · simp [mul_right_comm _ ((p⁻¹ : Rˣ) : R), ← star_mul]
  inv_val := by
    rw [fromCols_middleInclusionMatrix]
    refine fromBlocks_one_mul_eq_one κ ϱ (fromBlocks_scaleAt_mul_eq_one κ k₀ ?_ ?_)
    · simp [← star_mul]
    · simp [mul_comm (star ((p⁻¹ : Rˣ) : R))]

/-- Conjugating the hyperbolic block form by a block-diagonal matrix with middle block
`A` conjugates its middle block by `A`. -/
theorem fromBlocks_conjTranspose_hyperbolicForm_mul {κ : Type*} [Fintype κ]
    {R : Type*} [CommRing R] [StarRing R] (ϱ : ℕ)
    {A : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R) :
    ((Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks A 0 0 1) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R))ᴴ *
        Matrix.fromBlocks 0 (Matrix.fromCols 0 1) (Matrix.fromRows 0 1)
          (Matrix.fromBlocks T 0 0 0) *
        (Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks A 0 0 1) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      Matrix.fromBlocks 0 (Matrix.fromCols 0 1) (Matrix.fromRows 0 1)
        (Matrix.fromBlocks (Aᴴ * T * A) 0 0 0) := by
  simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.fromCols_mul_fromBlocks, Matrix.fromBlocks_mul_fromRows]

/-- The change of basis to the lattice basis intertwines the standard and lattice Gram
matrices. -/
theorem gram_besselLatticeBasis (ϱ : ℕ) (p : Rˣ) (N : R) (hN : (p : R) * star (p : R) = N) :
    star ((besselLatticeBasis κ k₀ ϱ p : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *
        splitGram ϱ (middleGram N) *
      ((besselLatticeBasis κ k₀ ϱ p : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      splitGram ϱ (latticeMiddleGram κ k₀ N) := by
  subst hN
  have h_norm : (p : R) * star (p : R) * (star ((p⁻¹ : Rˣ) : R) * ((p⁻¹ : Rˣ) : R)) = 1 := by
    grind [Units.mul_inv, star_mul, star_one]
  let A : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R :=
    Matrix.fromBlocks (scaleAt κ k₀ (star ((p⁻¹ : Rˣ) : R))) 0
      (Matrix.of fun _ j ↦ if j = k₀ then (((p * star p)⁻¹ : Rˣ) : R) else 0) 1
  have h_mid : Aᴴ * middleGram ((p : R) * star (p : R)) * A =
      latticeMiddleGram κ k₀ ((p : R) * star (p : R)) := by
    ext (i | i) (j | j) <;>
      simp [A, latticeMiddleGram, scaleAt, Matrix.fromBlocks_conjTranspose,
        Matrix.mul_apply, Matrix.diagonal_apply, Pi.star_apply, Matrix.one_apply,
        Function.swap] <;>
      grind [star_star, star_mul, star_one, star_zero, Units.mul_inv, Units.inv_mul]
  have h_basis : ((besselLatticeBasis κ k₀ ϱ p : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks A 0 0 1) := rfl
  rw [star_eq_conjTranspose, h_basis]
  change (Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks A 0 0 1))ᴴ *
        hyperbolicGram (Fin ϱ) (middleGram ((p : R) * star (p : R))) *
        Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks A 0 0 1) =
      hyperbolicGram (Fin ϱ) (latticeMiddleGram κ k₀ ((p : R) * star (p : R)))
  rw [hyperbolicGram_eq_fromBlocks, fromBlocks_conjTranspose_hyperbolicForm_mul, h_mid,
    hyperbolicGram_eq_fromBlocks]

end LatticeBasis

/-- The leading principal minor of order `l`: the determinant of the upper-left `l × l`
submatrix. -/
def leadingMinor {R : Type*} [CommRing R] {i : ℕ} (Z : Matrix (Fin i) (Fin i) R)
    (l : Fin (i + 1)) : R :=
  (Z.submatrix (Fin.castLE l.is_le) (Fin.castLE l.is_le)).det

/-- The discriminant quantity `|D_{ϱ+1}|² − N²|D_ϱ|²` of a frame Gram matrix `Z`, where
`D_l` is the leading principal minor of order `l`. -/
def frameDisc {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} (N : R)
    (Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) R) : R :=
  let d : R := leadingMinor Z (Fin.last ϱ).castSucc
  Z.det * star Z.det - N ^ 2 * (d * star d)

/-- The identification of the finite-adelic unitary group, a subgroup of `GL`, with the
matrix unitary group, a submonoid of matrices: the domain of `TauCeti.splitInclusion`. -/
noncomputable def unitaryGroupHom (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (κ : Type*) [Fintype κ] [DecidableEq κ] :
    finiteAdelicUnitaryGroup E κ →* unitaryGroup κ 𝔸ᶠ[E] where
  toFun g := ⟨((g : GL κ 𝔸ᶠ[E]) : Matrix κ κ 𝔸ᶠ[E]),
    mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp g.property⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp)


/-- The identification of the unitary groups of two equal Gram matrices. -/
def unitaryGroupOfCongr {R : Type*} [CommRing R] [StarRing R] {n : Type*} [Fintype n]
    [DecidableEq n] {A B : Matrix n n R} (h : A = B) :
    unitaryGroupOf A ≃* unitaryGroupOf B where
  toFun g := ⟨(g : GL n R), h ▸ g.property⟩
  invFun g := ⟨(g : GL n R), h.symm ▸ g.property⟩
  left_inv _g := Subtype.ext rfl
  right_inv _g := Subtype.ext rfl
  map_mul' _g _h := Subtype.ext rfl

variable (E : Type*) [Field E] [NumberField E] [IsCMField E] (ϱ : ℕ)
  (κ : Type*) [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  (μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))))

namespace Filling

variable {E ϱ κ μ μq} (S : Filling E ϱ κ μ μq) (k₀ : κ)

/-- The Gram matrix of the full framed space over `R` in the standard basis. -/
abbrev stdGram (R : Type*) [CommRing R] :
    Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R :=
  splitGram ϱ (middleGram ((S.N : R)))

/-- `G(R)`: the unitary group of the full framed space over `R` in the standard basis. -/
noncomputable def G (R : Type*) [CommRing R] [StarRing R] :
    Subgroup (GL (BesselIndex ϱ κ) R) :=
  unitaryGroupOf (stdGram S R)

/-- The finite-adelic unitary group of the full framed space in the lattice basis. -/
noncomputable def GFin : Subgroup (GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :=
  unitaryGroupOf (splitGram ϱ (latticeMiddleGram κ k₀ ((S.N : 𝔸ᶠ[E]))))

/-- The change of basis from the standard basis to the lattice basis, as an isomorphism of
unitary groups. -/
noncomputable def toLatticeBasis : G S 𝔸ᶠ[E] ≃* GFin S k₀ :=
  Matrix.unitaryGroupOf.frameEquiv (x := besselLatticeBasis κ k₀ ϱ (S.π))
    (gram_besselLatticeBasis κ k₀ ϱ (S.π) ((S.N : 𝔸ᶠ[E])) (by exact_mod_cast S.π_mul_star))

/-- `K`: the stabiliser of the standard lattice in the lattice-basis group, that is, its
integral points. -/
noncomputable def latticeStabilizer : Subgroup (GFin S k₀) :=
  (FiniteAdeleRing.integralGL E (BesselIndex ϱ κ) (R := 𝓞 E)).range.subgroupOf (GFin S k₀)

/-- `ι`: the inclusion of the finite-adelic points of `U(X₀)` in the lattice-basis group. -/
noncomputable def inclHFin : finiteAdelicUnitaryGroup E κ →* GFin S k₀ :=
  (toLatticeBasis S k₀).toMonoidHom.comp
    ((splitInclusion ϱ ((S.N : 𝔸ᶠ[E]))).comp (unitaryGroupHom E κ))

/-- The target of reduction at the chosen places: the product of the general linear groups
of the residue fields at the chosen places above `p₀` and `p₁`. -/
abbrev ResidueGL :=
  ∀ (i : Fin 2) (w : S.chosen i),
    GL (BesselIndex ϱ κ) (ResidueField (w.val.adicCompletionIntegers E))

/-- The integral preimage of an element of `K` under `integralGL`. -/
noncomputable def toIntegral :
    latticeStabilizer S k₀ →*
      GL (BesselIndex ϱ κ) (FiniteAdeleRing.integralAdeles (𝓞 E) E) :=
  ((FiniteAdeleRing.integralGL E (BesselIndex ϱ κ) (R := 𝓞 E)).ofInjective
    (FiniteAdeleRing.integralGL_injective E (BesselIndex ϱ κ))).symm.toMonoidHom.comp
    (((GFin S k₀).subtype.comp (latticeStabilizer S k₀).subtype).codRestrict
      (FiniteAdeleRing.integralGL E (BesselIndex ϱ κ) (R := 𝓞 E)).range
      (fun g ↦ Subgroup.mem_subgroupOf.mp g.property))

/-- Reduction of an element of `K` at one chosen place. -/
noncomputable def reductionAt (i : Fin 2) (w : S.chosen i) :
    latticeStabilizer S k₀ →*
      GL (BesselIndex ϱ κ) (ResidueField (w.val.adicCompletionIntegers E)) :=
  (GeneralLinearGroup.map (residue (w.val.adicCompletionIntegers E))).comp
    ((GeneralLinearGroup.map (FiniteAdeleRing.integralProj E w.val)).comp (toIntegral S k₀))

/-- `red`: the reduction of `K` at all the chosen places. -/
noncomputable def reduction : latticeStabilizer S k₀ →* ResidueGL S :=
  MonoidHom.pi fun i ↦ MonoidHom.pi fun w ↦ reductionAt S k₀ i w

/-- `K(M)`: the principal level, the kernel of reduction at the chosen places. -/
noncomputable def principalLevel : Subgroup (GFin S k₀) :=
  (reduction S k₀).ker.map (latticeStabilizer S k₀).subtype

/-- The reduced image of a subgroup of the lattice-basis group at the chosen places. -/
noncomputable def reducedImage (A : Subgroup (GFin S k₀)) : Subgroup (ResidueGL S) :=
  (A.subgroupOf (latticeStabilizer S k₀)).map (reduction S k₀)

/-- `Z(γ)`: the frame Gram matrix of a rational element `γ`. -/
noncomputable def frameProducts (γ : G S E) : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) E :=
  Matrix.frameGram (middleGram ((S.N : E)))
    ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E)

/-- The discriminant quantity of the frame Gram matrix of `γ`. -/
noncomputable def termDisc (γ : G S E) : E :=
  frameDisc ((S.N : E)) (frameProducts S γ)

/-- The generator `ϖ` of the different is nonzero. -/
theorem ϖ_ne_zero : S.ϖ ≠ 0 := by
  intro h
  have hbot : Ideal.span {S.ϖ} = ⊥ := by simp [h]
  rw [← S.differentIdeal_eq] at hbot
  exact differentIdeal_ne_bot hbot

/-- The number `κ_v` is nonzero. -/
theorem kappa_ne_zero (Φ : CMType E) (v : InfinitePlace E) : S.kappa Φ v ≠ 0 := by
  have hϖE : (S.ϖ : E) ≠ 0 := by exact_mod_cast S.ϖ_ne_zero
  have hΦϖ : Φ.embedding v (S.ϖ : E) ≠ 0 :=
    (isUnit_iff_ne_zero.mpr hϖE).map (Φ.embedding v) |>.ne_zero
  have hM : (S.M : ℂ) ≠ 0 := by
    have hMℕ : S.M ≠ 0 :=
      Nat.mul_ne_zero (S.prime_p 0).pos.ne' (S.prime_p 1).pos.ne'
    exact_mod_cast hMℕ
  intro hκ
  apply hΦϖ
  have h0 : (S.M : ℂ) * Φ.embedding v (S.ϖ : E) / (2 * Real.pi * Complex.I) = 0 := by
    rw [← S.coe_kappa Φ v, hκ]
    simp
  have hden : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  rcases div_eq_zero_iff.mp h0 with h | h
  · exact (mul_eq_zero.mp h).resolve_left hM
  · exact absurd h hden

/-- The scales of the normalised basis at `v`: `κ_v^(ϱ−a)/√N` on `e_a`, `1` on `X₀`,
`1/√N` on `z`, and the inverse of the scale of `e_a` on `e*_a`. -/
noncomputable def basisScale (Φ : CMType E) (v : InfinitePlace E) : BesselIndex ϱ κ → ℂ :=
  let s (a : ℕ) : ℝ := S.kappa Φ v ^ (ϱ - a) / Real.sqrt (S.N : ℝ)
  Sum.elim (fun a : Fin ϱ ↦ (s a : ℂ))
    (Sum.elim (Sum.elim (fun _ : κ ↦ 1) (fun _ : Unit ↦ (s ϱ : ℂ)))
      (fun a : Fin ϱ ↦ ((s a : ℂ))⁻¹))

/-- All the scales of the normalised basis at `v` are nonzero. -/
theorem basisScale_ne_zero (Φ : CMType E) (v : InfinitePlace E) :
    ∀ i : BesselIndex ϱ κ, S.basisScale Φ v i ≠ 0 := by
  have hN : 0 < S.N := by
    have h5 := S.five_le_N
    omega
  have hs : ∀ a : ℕ, S.kappa Φ v ^ (ϱ - a) / Real.sqrt (S.N : ℝ) ≠ 0 := by
    intro a
    apply div_ne_zero (pow_ne_zero _ (S.kappa_ne_zero Φ v))
    exact (Real.sqrt_pos_of_pos (by exact_mod_cast hN)).ne'
  intro i
  obtain (a | (i | u) | a) := i
  · simp only [basisScale, Sum.elim_inl]
    exact Complex.ofReal_ne_zero.mpr (hs a)
  · simp only [basisScale, Sum.elim_inr, Sum.elim_inl]
    exact one_ne_zero
  · simp only [basisScale, Sum.elim_inr, Sum.elim_inl]
    exact Complex.ofReal_ne_zero.mpr (hs ϱ)
  · simp only [basisScale, Sum.elim_inr]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (hs a))

/-- The invertible diagonal complex matrix of the scales of the normalised basis at `v`. -/
noncomputable def basisScaleGL (Φ : CMType E) (v : InfinitePlace E) :
    GL (BesselIndex ϱ κ) ℂ :=
  Matrix.GeneralLinearGroup.diagonal
    fun i ↦ Units.mk0 (S.basisScale Φ v i) (S.basisScale_ne_zero Φ v i)

/-- The matrix underlying `basisScaleGL` is the diagonal matrix of scales. -/
theorem coe_basisScaleGL (Φ : CMType E) (v : InfinitePlace E) :
    ((S.basisScaleGL Φ v : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) =
      Matrix.diagonal (S.basisScale Φ v) := by
  simp [basisScaleGL]

/-- Rescaling by the diagonal matrix of scales carries the Gram matrix of the full space
over `ℂ` in the standard basis to the one whose middle block is `middleGram 1`. -/
theorem conjTranspose_basisScaleGL_mul_splitGram_mul (Φ : CMType E)
    (v : InfinitePlace E) :
    star ((S.basisScaleGL Φ v : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
        splitGram ϱ (middleGram ((S.N : ℂ))) *
      ((S.basisScaleGL Φ v : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) =
      splitGram ϱ (middleGram (1 : ℂ)) := by
  have hκ : S.kappa Φ v ≠ 0 := S.kappa_ne_zero Φ v
  have hN : (S.N : ℂ) ≠ 0 := by
    have h5 := S.five_le_N
    exact Nat.cast_ne_zero.mpr (by omega : S.N ≠ 0)
  have hSqrt : ((Real.sqrt (S.N : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (by
        have h5 := S.five_le_N
        omega))).ne'
  have hKappaPow : ∀ e : ℕ, ((S.kappa Φ v : ℂ)) ^ e ≠ 0 :=
    fun e ↦ pow_ne_zero e (Complex.ofReal_ne_zero.mpr hκ)
  have hSqrtSqrt : ((Real.sqrt (S.N : ℝ) : ℂ)) * ((Real.sqrt (S.N : ℝ) : ℂ)) = (S.N : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [coe_basisScaleGL]
  ext (a | (i | ⟨⟩) | a) (b | (j | ⟨⟩) | b) <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
      Finset.mem_univ, basisScale, Sum.elim_inl, Sum.elim_inr, Matrix.one_apply] <;>
    grind

/-- A ring homomorphism maps the standard Gram matrix to the standard Gram matrix. -/
theorem map_stdGram {R : Type*} [CommRing R] {T : Type*} [CommRing T]
    (f : R →+* T) : (stdGram S R).map f = stdGram S T := by
  ext (a | (i | ⟨⟩) | a) (b | (j | ⟨⟩) | b) <;> simp [stdGram, Matrix.one_apply]

/-- The map on unitary groups of the full space induced by a star-preserving ring
homomorphism. -/
noncomputable def mapG {R : Type*} [CommRing R] [StarRing R] {T : Type*} [CommRing T]
    [StarRing T] (f : R →+* T) (hf : ∀ r, f (star r) = star (f r)) :
    G S R →* G S T :=
  (unitaryGroupOfCongr (S.map_stdGram f)).toMonoidHom.comp
    (unitaryGroupOf.map (f := f) hf)

/-- The rational points of the unitary group of the full space, in the lattice basis at
the finite places. -/
noncomputable def ratToFin : G S E →* GFin S k₀ :=
  (toLatticeBasis S k₀).toMonoidHom.comp
    (mapG S (algebraMap E 𝔸ᶠ[E]) (fun r ↦ algebraMap_star_comm r))

/-- The rational points of the unitary group of the full space, rescaled at each infinite
place into `G₁`. -/
noncomputable def ratToInf (Φ : CMType E) :
    G S E →* InfinitePlace E →
      ↥(unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :=
  MonoidHom.pi fun v ↦
    (unitaryGroupOf.frameEquiv (x := basisScaleGL S Φ v)
      (conjTranspose_basisScaleGL_mul_splitGram_mul S Φ v)).toMonoidHom.comp
      (mapG S (Φ.embedding v) (fun r ↦ by
        change Φ.embedding v (complexConj E r) = conj (Φ.embedding v r)
        exact complexEmbedding_complexConj E (Φ.embedding v) r))

end Filling

end TauCeti.SecondMoment
