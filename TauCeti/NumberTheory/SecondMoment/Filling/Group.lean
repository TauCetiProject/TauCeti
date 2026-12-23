/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.LatticeBasis
public import TauCeti.LinearAlgebra.Matrix.LU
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
lattice basis `TauCeti.besselLatticeBasis`, in which `x_{k₀}` is replaced by
`x_{k₀}/(star π) + z/N`. This file builds the group-theoretic package of the second-moment
section in the lattice basis: the unitary groups in both bases and the change of basis between
them, the group `K` of integral points of the lattice-basis group (the stabiliser of the lattice
spanned by the lattice basis) and its reduction at the chosen places, the principal level
`K(M)`, and the maps from the rational and `U(X₀)` points. At the infinite places it builds the
diagonal rescaling by the scales `κ_v^(ϱ−a)/√N` and the resulting map to `G₁`.

Unlike the source's shape, `TauCeti.SecondMoment.Filling` does not carry the index `k₀`
as data, so `k₀` is an explicit parameter throughout. The maps `ratToFin` and `ratToInf`
are defined directly from the rational points; the source routes them through the unitary
group over the full adele ring, which in the source is a product ring, while here the
archimedean and finite components are taken separately.

## Main definitions

* `TauCeti.SecondMoment.Filling.G`, `TauCeti.SecondMoment.Filling.GFin`: the unitary
  groups of `V` over a star ring, in the standard and lattice bases.
* `TauCeti.SecondMoment.Filling.latticeStabilizer`: the group `K` of integral points of the
  lattice-basis group.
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

## Main statements

* `TauCeti.SecondMoment.Filling.mem_latticeStabilizer_iff`,
  `TauCeti.SecondMoment.Filling.mem_principalLevel_iff`,
  `TauCeti.SecondMoment.Filling.mem_reducedImage_iff`: membership in `K`, `K(M)` and reduced
  images.
* `TauCeti.SecondMoment.Filling.coe_toLatticeBasis`,
  `TauCeti.SecondMoment.Filling.coe_toLatticeBasis_symm`,
  `TauCeti.SecondMoment.Filling.coe_inclHFin`, `TauCeti.SecondMoment.Filling.coe_ratToFin`,
  `TauCeti.SecondMoment.Filling.coe_ratToInf_apply`: the matrices of the maps between the groups.
* `TauCeti.SecondMoment.Filling.inclHFin_mem_besselH`: `ι(h)` fixes `e_a`, `z` and `e*_a`.
* `TauCeti.SecondMoment.Filling.frameGram_ratToFin`: the frame Gram matrix of a rational element
  in the lattice basis is its frame Gram matrix `Z(γ)` in the standard basis.

## References

* Adapted from `New.Filling.G`, `New.Filling.GFin`, `New.Filling.latticeStabilizer`,
  `New.Filling.reduction`, `New.Filling.principalLevel`, `New.Filling.reducedImage`,
  `New.Filling.toLatticeBasis`, `New.Filling.inclHFin`, `New.Filling.basisScale`,
  `New.Filling.basisScaleGL`, `New.Filling.ratToInf` and `New.Filling.ratToFin` in
  `grh-lean` (revision `72fead1`, `grh/src/New/Spanning/Unfolding/Setup.lean`, Apache 2.0,
  Copyright 2026 Anthropic PBC). The source's `New.frameDisc` and `New.leadingMinor` are
  replaced by `TauCeti.besselFrameDiscriminant`.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.IsCMField
open IsLocalRing Matrix MeasureTheory
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti.SecondMoment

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
noncomputable abbrev G (R : Type*) [CommRing R] [StarRing R] :
    Subgroup (GL (BesselIndex ϱ κ) R) :=
  unitaryGroupOf (stdGram S R)

/-- The finite-adelic unitary group of the full framed space in the lattice basis. -/
noncomputable abbrev GFin : Subgroup (GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :=
  unitaryGroupOf (splitGram ϱ (latticeMiddleGram κ k₀ ((S.N : 𝔸ᶠ[E]))))

/-- Membership in `G(R)` is the equation `star g * stdGram * g = stdGram`. -/
theorem mem_G_iff {R : Type*} [CommRing R] [StarRing R] {g : GL (BesselIndex ϱ κ) R} :
    g ∈ G S R ↔ star (g : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) * stdGram S R * g =
      stdGram S R :=
  mem_unitaryGroupOf_iff

/-- Membership in the lattice-basis group is preservation of the lattice-basis Gram matrix. -/
theorem mem_GFin_iff {g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]} :
    g ∈ GFin S k₀ ↔
      star (g : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) *
          splitGram ϱ (latticeMiddleGram κ k₀ ((S.N : 𝔸ᶠ[E]))) * g =
        splitGram ϱ (latticeMiddleGram κ k₀ ((S.N : 𝔸ᶠ[E]))) :=
  mem_unitaryGroupOf_iff

/-- The change of basis from the standard basis to the lattice basis, as an isomorphism of
unitary groups. -/
noncomputable def toLatticeBasis : G S 𝔸ᶠ[E] ≃* GFin S k₀ :=
  Matrix.unitaryGroupOf.frameEquiv (x := besselLatticeBasis κ k₀ ϱ (S.π))
    (conjTranspose_besselLatticeBasis_mul_splitGram_mul κ k₀ ϱ (S.π) ((S.N : 𝔸ᶠ[E]))
      (by exact_mod_cast S.π_mul_star))

/-- The change of basis to the lattice basis is conjugation by `besselLatticeBasis`. -/
@[simp]
theorem coe_toLatticeBasis (g : G S 𝔸ᶠ[E]) :
    (toLatticeBasis S k₀ g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (besselLatticeBasis κ k₀ ϱ S.π)⁻¹ * g * besselLatticeBasis κ k₀ ϱ S.π :=
  unitaryGroupOf.coe_frameEquiv _ g

/-- The change back from the lattice basis is conjugation by the inverse of
`besselLatticeBasis`. -/
@[simp]
theorem coe_toLatticeBasis_symm (g : GFin S k₀) :
    ((toLatticeBasis S k₀).symm g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      besselLatticeBasis κ k₀ ϱ S.π * g * (besselLatticeBasis κ k₀ ϱ S.π)⁻¹ :=
  unitaryGroupOf.coe_frameEquiv_symm _ g

/-- `K`: the integral points of the lattice-basis group, that is, the stabiliser of the lattice
spanned by the lattice basis. -/
noncomputable def latticeStabilizer : Subgroup (GFin S k₀) :=
  (FiniteAdeleRing.integralGL E (BesselIndex ϱ κ) (R := 𝓞 E)).range.subgroupOf (GFin S k₀)

/-- An element of the lattice-basis group lies in `K` exactly when it is the image of an
integral invertible matrix. -/
theorem mem_latticeStabilizer_iff_mem_range {g : GFin S k₀} :
    g ∈ latticeStabilizer S k₀ ↔
      (g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) ∈
        (FiniteAdeleRing.integralGL E (BesselIndex ϱ κ) (R := 𝓞 E)).range :=
  Subgroup.mem_subgroupOf

/-- An element of the lattice-basis group lies in `K` exactly when its entries and the entries
of its inverse are integral. -/
theorem mem_latticeStabilizer_iff {g : GFin S k₀} :
    g ∈ latticeStabilizer S k₀ ↔
      (∀ i j, ((g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) i j ∈
        FiniteAdeleRing.integralAdeles (𝓞 E) E) ∧
      ∀ i j, (↑(g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E])⁻¹ :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) i j ∈
        FiniteAdeleRing.integralAdeles (𝓞 E) E :=
  (mem_latticeStabilizer_iff_mem_range S k₀).trans FiniteAdeleRing.mem_range_integralGL_iff

/-- `ι`: the inclusion of the finite-adelic points of `U(X₀)` in the lattice-basis group. -/
noncomputable def inclHFin : finiteAdelicUnitaryGroup E κ →* GFin S k₀ :=
  (toLatticeBasis S k₀).toMonoidHom.comp
    ((splitInclusion ϱ ((S.N : 𝔸ᶠ[E]))).comp
      (unitarySubgroupUnitsEquiv (M := Matrix κ κ 𝔸ᶠ[E])).toMonoidHom)

/-- `ι(h)` is the block-diagonal matrix `diag(1, h, 1, 1)` moved to the lattice basis. -/
@[simp]
theorem coe_inclHFin (h : finiteAdelicUnitaryGroup E κ) :
    (inclHFin S k₀ h : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (besselLatticeBasis κ k₀ ϱ S.π)⁻¹ *
        (splitInclusion ϱ ((S.N : 𝔸ᶠ[E])) (unitarySubgroupUnitsEquiv h) :
          GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) *
        besselLatticeBasis κ k₀ ϱ S.π := by
  simp only [inclHFin, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, coe_toLatticeBasis]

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

/-- `toIntegral g` is the integral matrix whose image in `GL_n(𝔸_f)` is `g`. -/
@[simp]
theorem integralGL_toIntegral (g : latticeStabilizer S k₀) :
    FiniteAdeleRing.integralGL E (BesselIndex ϱ κ) (toIntegral S k₀ g) =
      ((g : GFin S k₀) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) := by
  simp only [toIntegral, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MonoidHom.apply_ofInjective_symm]
  -- `MonoidHom.codRestrict` only attaches the proof that `g` lies in the range of `integralGL`
  exact congrArg Subtype.val (MonoidHom.codRestrict_apply _ _ _ g)

/-- `red`: the reduction of `K` at all the chosen places. -/
noncomputable def reduction : latticeStabilizer S k₀ →* ResidueGL S :=
  MonoidHom.pi fun i ↦
    (FiniteAdeleRing.integralGLResiduePi E (BesselIndex ϱ κ) (fun w : S.chosen i ↦ w.val)).comp
      (toIntegral S k₀)

/-- The component of `red g` at a chosen place `w` is the residue of the integral matrix
`toIntegral g` at `w`. -/
@[simp]
theorem reduction_apply (g : latticeStabilizer S k₀) (i : Fin 2) (w : S.chosen i) :
    reduction S k₀ g i w =
      GeneralLinearGroup.map (residue (w.val.adicCompletionIntegers E))
        (GeneralLinearGroup.map (FiniteAdeleRing.integralProj E w.val) (toIntegral S k₀ g)) := by
  simp only [reduction, MonoidHom.pi_apply, MonoidHom.comp_apply,
    FiniteAdeleRing.integralGLResiduePi_apply]

/-- `K(M)`: the principal level, the kernel of reduction at the chosen places. -/
noncomputable def principalLevel : Subgroup (GFin S k₀) :=
  (reduction S k₀).ker.map (latticeStabilizer S k₀).subtype

/-- An element lies in `K(M)` exactly when it lies in `K` and reduces to `1` at the chosen
places. -/
theorem mem_principalLevel_iff {g : GFin S k₀} :
    g ∈ principalLevel S k₀ ↔ ∃ h : g ∈ latticeStabilizer S k₀, reduction S k₀ ⟨g, h⟩ = 1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.property, MonoidHom.mem_ker.mp hx⟩
  · rintro ⟨h, hr⟩
    exact ⟨⟨g, h⟩, MonoidHom.mem_ker.mpr hr, rfl⟩

/-- The principal level `K(M)` is contained in `K`. -/
theorem principalLevel_le_latticeStabilizer : principalLevel S k₀ ≤ latticeStabilizer S k₀ :=
  Subgroup.map_subtype_le _

/-- The reduced image of a subgroup of the lattice-basis group at the chosen places. -/
noncomputable def reducedImage (A : Subgroup (GFin S k₀)) : Subgroup (ResidueGL S) :=
  (A.subgroupOf (latticeStabilizer S k₀)).map (reduction S k₀)

/-- The reduced image of `A` consists of the reductions of the elements of `A ∩ K`. -/
theorem mem_reducedImage_iff {A : Subgroup (GFin S k₀)} {r : ResidueGL S} :
    r ∈ reducedImage S k₀ A ↔
      ∃ g : latticeStabilizer S k₀, (g : GFin S k₀) ∈ A ∧ reduction S k₀ g = r :=
  Iff.rfl

/-- `Z(γ)`: the frame Gram matrix of a rational element `γ`. -/
noncomputable def frameProducts (γ : G S E) : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) E :=
  Matrix.frameGram (middleGram ((S.N : E)))
    ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E)

theorem frameProducts_def (γ : G S E) :
    S.frameProducts γ = Matrix.frameGram (middleGram ((S.N : E)))
      ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) :=
  (rfl)

/-- The discriminant quantity `|D_{ϱ+1}|² − N²|D_ϱ|²` of the frame Gram matrix of `γ`,
where `D_l` is its leading principal minor of order `l`. -/
noncomputable def termDisc (γ : G S E) : E :=
  besselFrameDiscriminant ((S.N : E))
    ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E)

theorem termDisc_def (γ : G S E) :
    S.termDisc γ = besselFrameDiscriminant ((S.N : E))
      ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) :=
  (rfl)

/-- The discriminant quantity `termDisc γ` in terms of the frame Gram matrix `Z(γ)` and its
leading principal block of order `ϱ`. -/
theorem termDisc_eq (γ : G S E) :
    S.termDisc γ = (S.frameProducts γ).det * star (S.frameProducts γ).det -
      (S.N : E) ^ 2 * (((S.frameProducts γ).leadingBlock ϱ (Nat.le_succ ϱ)).det *
        star ((S.frameProducts γ).leadingBlock ϱ (Nat.le_succ ϱ)).det) := by
  rw [termDisc, besselFrameDiscriminant_def, frameProducts, Matrix.leadingBlock_eq_submatrix]
  -- `Fin.castLE (Nat.le_succ ϱ)` and `Fin.castSucc` agree definitionally
  rfl

/-- The scales of the normalised basis at `v`: `κ_v^(ϱ−a)/√N` on `e_a`, `1` on `X₀`,
`1/√N` on `z`, and the inverse of the scale of `e_a` on `e*_a`. -/
noncomputable def basisScale (Φ : CMType E) (v : InfinitePlace E) : BesselIndex ϱ κ → ℂ :=
  let s (a : ℕ) : ℝ := S.kappa Φ v ^ (ϱ - a) / Real.sqrt (S.N : ℝ)
  Sum.elim (fun a : Fin ϱ ↦ (s a : ℂ))
    (Sum.elim (Sum.elim (fun _ : κ ↦ 1) (fun _ : Unit ↦ (s ϱ : ℂ)))
      (fun a : Fin ϱ ↦ ((s a : ℂ))⁻¹))

/-- The scale of `e_a` is `κ_v^(ϱ−a)/√N`. -/
@[simp]
theorem basisScale_inl (Φ : CMType E) (v : InfinitePlace E) (a : Fin ϱ) :
    S.basisScale Φ v (Sum.inl a) =
      ((S.kappa Φ v ^ (ϱ - (a : ℕ)) / Real.sqrt (S.N : ℝ) : ℝ) : ℂ) :=
  (rfl)

/-- The scale of `x_i` is `1`. -/
@[simp]
theorem basisScale_inr_inl_inl (Φ : CMType E) (v : InfinitePlace E) (i : κ) :
    S.basisScale Φ v (Sum.inr (Sum.inl (Sum.inl i))) = 1 :=
  (rfl)

/-- The scale of `z` is `1/√N`. -/
@[simp]
theorem basisScale_inr_inl_inr (Φ : CMType E) (v : InfinitePlace E) (u : Unit) :
    S.basisScale Φ v (Sum.inr (Sum.inl (Sum.inr u))) = ((Real.sqrt (S.N : ℝ) : ℝ) : ℂ)⁻¹ := by
  simp [basisScale]

/-- The scale of `e*_a` is the inverse of the scale of `e_a`. -/
@[simp]
theorem basisScale_inr_inr (Φ : CMType E) (v : InfinitePlace E) (a : Fin ϱ) :
    S.basisScale Φ v (Sum.inr (Sum.inr a)) =
      (((S.kappa Φ v ^ (ϱ - (a : ℕ)) / Real.sqrt (S.N : ℝ) : ℝ) : ℂ))⁻¹ :=
  (rfl)

/-- All the scales of the normalised basis at `v` are nonzero. -/
theorem basisScale_ne_zero (Φ : CMType E) (v : InfinitePlace E) :
    ∀ i : BesselIndex ϱ κ, S.basisScale Φ v i ≠ 0 := by
  have hN : 0 < S.N := S.prime_N.pos
  have hs : ∀ a : ℕ, S.kappa Φ v ^ (ϱ - a) / Real.sqrt (S.N : ℝ) ≠ 0 := by
    intro a
    apply div_ne_zero (pow_ne_zero _ (S.kappa_ne_zero Φ v))
    exact (Real.sqrt_pos_of_pos (by exact_mod_cast hN)).ne'
  rintro (a | (i | u) | a)
  · exact basisScale_inl S Φ v a ▸ Complex.ofReal_ne_zero.mpr (hs a)
  · exact basisScale_inr_inl_inl S Φ v i ▸ one_ne_zero
  · rw [basisScale_inr_inl_inr]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (by exact_mod_cast hN)).ne')
  · exact basisScale_inr_inr S Φ v a ▸ inv_ne_zero (Complex.ofReal_ne_zero.mpr (hs a))

/-- The invertible diagonal complex matrix of the scales of the normalised basis at `v`. -/
noncomputable def basisScaleGL (Φ : CMType E) (v : InfinitePlace E) :
    GL (BesselIndex ϱ κ) ℂ :=
  Matrix.GeneralLinearGroup.diagonal
    fun i ↦ Units.mk0 (S.basisScale Φ v i) (S.basisScale_ne_zero Φ v i)

/-- The matrix underlying `basisScaleGL` is the diagonal matrix of scales. -/
@[simp]
theorem coe_basisScaleGL (Φ : CMType E) (v : InfinitePlace E) :
    ((S.basisScaleGL Φ v : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) =
      Matrix.diagonal (S.basisScale Φ v) := by
  simp [basisScaleGL]

/-- Rescaling by the diagonal matrix of scales carries the Gram matrix of the full space
over `ℂ` in the standard basis to the one whose middle block is `middleGram 1`. -/
theorem conjTranspose_basisScaleGL_mul_splitGram_mul (Φ : CMType E)
    (v : InfinitePlace E) :
    ((S.basisScaleGL Φ v : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)ᴴ *
        splitGram ϱ (middleGram ((S.N : ℂ))) *
      ((S.basisScaleGL Φ v : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) =
      splitGram ϱ (middleGram (1 : ℂ)) := by
  have hκ : S.kappa Φ v ≠ 0 := S.kappa_ne_zero Φ v
  have hN : (S.N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr S.prime_N.ne_zero
  have hSqrt : ((Real.sqrt (S.N : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr S.prime_N.pos)).ne'
  have hKappaPow : ∀ e : ℕ, ((S.kappa Φ v : ℂ)) ^ e ≠ 0 :=
    fun e ↦ pow_ne_zero e (Complex.ofReal_ne_zero.mpr hκ)
  have hSqrtSqrt : ((Real.sqrt (S.N : ℝ) : ℂ)) * ((Real.sqrt (S.N : ℝ) : ℂ)) = (S.N : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [coe_basisScaleGL]
  ext (a | (i | ⟨⟩) | a) (b | (j | ⟨⟩) | b) <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Finset.mem_univ, Matrix.one_apply] <;>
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
  (MulEquiv.subgroupCongr (congrArg unitaryGroupOf (S.map_stdGram f))).toMonoidHom.comp
    (unitaryGroupOf.map (f := f) hf)

/-- `mapG` applies the ring homomorphism to the entries. -/
@[simp]
theorem coe_mapG {R : Type*} [CommRing R] [StarRing R] {T : Type*} [CommRing T] [StarRing T]
    (f : R →+* T) (hf : ∀ r, f (star r) = star (f r)) (g : G S R) :
    (mapG S f hf g : GL (BesselIndex ϱ κ) T) =
      GeneralLinearGroup.map f (g : GL (BesselIndex ϱ κ) R) := by
  rw [mapG, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.subgroupCongr_apply,
    unitaryGroupOf.coe_map]

/-- The rational points of the unitary group of the full space, in the lattice basis at
the finite places. -/
noncomputable def ratToFin : G S E →* GFin S k₀ :=
  (toLatticeBasis S k₀).toMonoidHom.comp
    (mapG S (algebraMap E 𝔸ᶠ[E]) (fun r ↦ algebraMap_star_comm r))

/-- A rational point in the lattice basis at the finite places. -/
@[simp]
theorem coe_ratToFin (γ : G S E) :
    (ratToFin S k₀ γ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (besselLatticeBasis κ k₀ ϱ S.π)⁻¹ *
        GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ : GL (BesselIndex ϱ κ) E) *
        besselLatticeBasis κ k₀ ϱ S.π := by
  rw [ratToFin, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, coe_toLatticeBasis, coe_mapG]

/-- The rational points of the unitary group of the full space, rescaled at each infinite
place into `G₁`. -/
noncomputable def ratToInf (Φ : CMType E) :
    G S E →* InfinitePlace E →
      ↥(unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :=
  MonoidHom.pi fun v ↦
    (unitaryGroupOf.frameEquiv (x := basisScaleGL S Φ v)
      (conjTranspose_basisScaleGL_mul_splitGram_mul S Φ v)).toMonoidHom.comp
      (mapG S (Φ.embedding v) (fun r ↦ by
        rw [star_eq_complexConj, complexEmbedding_complexConj, Complex.star_def]))

/-- A rational point rescaled at the infinite place `v`. -/
@[simp]
theorem coe_ratToInf_apply (Φ : CMType E) (γ : G S E) (v : InfinitePlace E) :
    (ratToInf S Φ γ v : GL (BesselIndex ϱ κ) ℂ) =
      (basisScaleGL S Φ v)⁻¹ *
        GeneralLinearGroup.map (Φ.embedding v) (γ : GL (BesselIndex ϱ κ) E) *
        basisScaleGL S Φ v := by
  simp only [ratToInf, MonoidHom.pi_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    unitaryGroupOf.coe_frameEquiv, coe_mapG]

/-! ### The inclusion of `U(X₀)` and the frame -/

/-- `ι(h)` fixes `e_a`, `z` and `e*_a`: it lies in `besselH`. -/
theorem inclHFin_mem_besselH (h : finiteAdelicUnitaryGroup E κ) :
    inclHFin S k₀ h ∈ besselH ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])) := by
  have hB := besselLatticeBasis_mem_columnRowFixingSubgroup κ k₀ ϱ S.π (R := 𝔸ᶠ[E])
  have hι := (mem_floorFixingSubgroup _ _).1 (splitInclusion_mem_floorFixingSubgroup (ϱ := ϱ)
    (S.N : 𝔸ᶠ[E]) (unitarySubgroupUnitsEquiv (M := Matrix κ κ 𝔸ᶠ[E]) h))
  have hι' : ((splitInclusion ϱ (S.N : 𝔸ᶠ[E])
      (unitarySubgroupUnitsEquiv (M := Matrix κ κ 𝔸ᶠ[E]) h) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E])) ∈
      columnRowFixingSubgroup 𝔸ᶠ[E] {j : BesselIndex ϱ κ | besselFloor j < ϱ + 1} ∅ :=
    mem_columnRowFixingSubgroup_iff.2 ⟨fun j hj i ↦ hι i j hj, by simp⟩
  have key : ((inclHFin S k₀ h : GFin S k₀) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) ∈
      columnRowFixingSubgroup 𝔸ᶠ[E] {j : BesselIndex ϱ κ | besselFloor j < ϱ + 1} ∅ := by
    have h_eq : ((inclHFin S k₀ h : GFin S k₀) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
        (besselLatticeBasis κ k₀ ϱ S.π)⁻¹ * (splitInclusion ϱ (S.N : 𝔸ᶠ[E])
          (unitarySubgroupUnitsEquiv (M := Matrix κ κ 𝔸ᶠ[E]) h) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) *
          besselLatticeBasis κ k₀ ϱ S.π :=
      coe_toLatticeBasis S k₀ _
    rw [h_eq]
    exact mul_mem (mul_mem (inv_mem hB) hι') hB
  rw [mem_floorFixingSubgroup]
  exact fun i j hj ↦ (mem_columnRowFixingSubgroup_iff.1 key).1 j hj i

/-- The frame Gram matrix of a rational `γ` in the lattice basis is its frame Gram matrix `Z(γ)`,
read in the finite adeles. -/
theorem frameGram_ratToFin (γ : G S E) :
    Matrix.frameGram (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E]))
        (((ratToFin S k₀ γ : GFin S k₀) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (S.frameProducts γ).map (algebraMap E 𝔸ᶠ[E]) := by
  set B : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E] :=
    ((besselLatticeBasis κ k₀ ϱ S.π : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) with hB_def
  set B' : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E] :=
    (((besselLatticeBasis κ k₀ ϱ S.π)⁻¹ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) with hB'_def
  set F : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) 𝔸ᶠ[E] :=
    (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]).submatrix (Equiv.refl _) besselFrame
  set g : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E] :=
    ((GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ : GL (BesselIndex ϱ κ) E) :
      GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E])
  -- `B` fixes the frame columns
  have hBF : B * F = F := by
    have hB := (mem_columnRowFixingSubgroup_iff.1
      (besselLatticeBasis_mem_columnRowFixingSubgroup κ k₀ ϱ S.π (R := 𝔸ᶠ[E]))).1
    refine Matrix.ext fun i a ↦ ?_
    have := hB (besselFrame a) (by rw [Set.mem_ofPred_eq, besselFloor_besselFrame]; exact a.isLt) i
    simpa [F, B, Matrix.mul_apply, Matrix.one_apply] using this
  -- `Bᴴ J B = J_L`, hence `J_L B⁻¹ = Bᴴ J`
  have hgram := conjTranspose_besselLatticeBasis_mul_splitGram_mul κ k₀ ϱ S.π ((S.N : 𝔸ᶠ[E]))
    (by exact_mod_cast S.π_mul_star)
  have hBB' : B * B' = 1 := by simp [B, B']
  have hJL : splitGram ϱ (latticeMiddleGram κ k₀ ((S.N : 𝔸ᶠ[E]))) * B' =
      Bᴴ * splitGram ϱ (middleGram ((S.N : 𝔸ᶠ[E]))) := by
    rw [← hgram, Matrix.mul_assoc, Matrix.mul_assoc, hBB',
      Matrix.mul_one]
  have hmap : splitGram ϱ (middleGram ((S.N : 𝔸ᶠ[E]))) * g =
      (splitGram ϱ (middleGram ((S.N : E))) *
        ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E)).map
        (algebraMap E 𝔸ᶠ[E]) := by
    have h := S.map_stdGram (algebraMap E 𝔸ᶠ[E])
    simp only [stdGram] at h
    rw [Matrix.map_mul, h]
    rfl
  rw [coe_ratToFin, ← Matrix.frameColumns_gram]
  simp only [Units.val_mul]
  rw [← hB'_def, ← hB_def]
  calc Fᴴ * splitGram ϱ (latticeMiddleGram κ k₀ ((S.N : 𝔸ᶠ[E]))) * (B' * g * B * F)
      = Fᴴ * (splitGram ϱ (middleGram ((S.N : 𝔸ᶠ[E]))) * g) * F := by
        rw [Matrix.mul_assoc B' g B, Matrix.mul_assoc B', Matrix.mul_assoc g, hBF,
          ← Matrix.mul_assoc, Matrix.mul_assoc Fᴴ, hJL, ← Matrix.mul_assoc Fᴴ Bᴴ,
          ← Matrix.conjTranspose_mul, hBF]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hmap, Matrix.conjTranspose_submatrix_one_besselFrame_mul, Matrix.mul_submatrix_one]
        refine Matrix.ext fun a b ↦ ?_
        simp only [frameProducts, Matrix.frameGram_apply, Matrix.submatrix_apply, Matrix.map_apply,
          id_eq, Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply]

end Filling

end TauCeti.SecondMoment
