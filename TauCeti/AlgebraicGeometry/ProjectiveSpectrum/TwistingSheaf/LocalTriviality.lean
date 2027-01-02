/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over

/-!
# Local trivializations of twisting sheaves

On the standard open of a homogeneous element `f` of degree one, multiplication by `fⁿ`
identifies the structure sheaf with the twisting sheaf `𝒪(n)`, for every integer `n`.
Here `fⁿ` is represented by the fraction `f ^ n.toNat / f ^ (-n).toNat`, so negative twists
are included without requiring a domain. These trivializations show that all twists are
invertible whenever the degree-one standard opens cover, in particular on the projective
spectrum of a symmetric algebra.

The construction uses the local-fraction realization of twisting sheaves and their
multiplication from `TwistingSheaf.Basic`. The standard chart trivialization is the one in
Hartshorne, *Algebraic Geometry*, II.5, in the discussion of the sheaves `𝒪(n)`.
-/

public section

noncomputable section

open CategoryTheory HomogeneousLocalization Opposite TopologicalSpace

namespace AlgebraicGeometry.Proj

universe u

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable {𝒜 : ℕ → σ} [GradedRing 𝒜]

namespace twistingSheaf

variable (n : ℤ) (f : A) (hf : f ∈ 𝒜 1) (U : (Proj 𝒜).Opens)
  (hU : U ≤ basicOpen 𝒜 f)

/-- The standard basis section `fⁿ` of `𝒪(n)` on an open contained in `D₊(f)`, for
a homogeneous element `f` of degree one. -/
def chartGenerator : Γ(twistingSheaf 𝒜 n, U) :=
  const (i := (-n).toNat) (j := n.toNat) (by omega)
    (f ^ n.toNat) (f ^ (-n).toNat)
    (by simpa using SetLike.pow_mem_graded n.toNat hf)
    (by simpa using SetLike.pow_mem_graded (-n).toNat hf) U
    (fun x hx ↦ fun h ↦ hU hx (x.isPrime.mem_of_pow_mem _ h))

/-- The standard basis section is the fraction `f ^ n.toNat / f ^ (-n).toNat`. -/
@[simp]
theorem chartGenerator_apply (x : U) :
    (chartGenerator n f hf U hU).val x =
      Localization.mk (f ^ n.toNat)
        ⟨f ^ (-n).toNat, fun h ↦ hU x.property (x.val.isPrime.mem_of_pow_mem _ h)⟩ :=
  (rfl)

/-- The standard basis sections commute with restriction. -/
@[simp]
theorem res_chartGenerator {V : (Proj 𝒜).Opens} (i : V ⟶ U) :
    (twistingSheaf 𝒜 n).presheaf.map i.op (chartGenerator n f hf U hU) =
      chartGenerator n f hf V (i.le.trans hU) :=
  (rfl)

/-- Multiplication of standard basis sections adds their degrees. -/
@[simp↓]
theorem mul_chartGenerator_apply (m : ℤ) (x : U) :
    (mul 𝒜 U m n (chartGenerator m f hf U hU) (chartGenerator n f hf U hU)).val x =
      (chartGenerator (m + n) f hf U hU).val x := by
  let := x.val.isPrime
  simp only [mul_apply, chartGenerator_apply, Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  -- Here `change` reduces the denominator subtype projections and `Submonoid.mul`,
  -- exposing the cross-multiplied equality in `A` for the exponent calculation.
  change f ^ (-(m + n)).toNat * (f ^ m.toNat * f ^ n.toNat) =
    (f ^ (-m).toNat * f ^ (-n).toNat) * f ^ (m + n).toNat
  simp only [← pow_add]
  congr 1
  omega

/-- The product of the standard basis sections of `𝒪(m)` and `𝒪(n)` is the standard basis
section of `𝒪(m + n)`. -/
@[simp]
theorem mul_chartGenerator (m : ℤ) :
    mul 𝒜 U m n (chartGenerator m f hf U hU) (chartGenerator n f hf U hU) =
      chartGenerator (m + n) f hf U hU :=
  ext fun x ↦ mul_chartGenerator_apply n f hf U hU m x

/-- The standard basis sections in opposite degrees multiply to one in each localization. -/
theorem chartGenerator_apply_mul_chartGenerator_neg_apply (x : U) :
    (chartGenerator n f hf U hU).val x * (chartGenerator (-n) f hf U hU).val x = 1 := by
  let := x.val.isPrime
  simp only [chartGenerator_apply, neg_neg]
  rw [Localization.mk_mul, mul_comm (f ^ n.toNat)]
  exact Localization.mk_self
    (⟨f ^ (-n).toNat, fun h ↦ hU x.property (x.val.isPrime.mem_of_pow_mem _ h)⟩ *
      ⟨f ^ n.toNat, fun h ↦ hU x.property (x.val.isPrime.mem_of_pow_mem _ h)⟩ :
        x.val.asHomogeneousIdeal.toIdeal.primeCompl)

/-- On a common subopen, changing the degree-one chart from `f` to `g` multiplies the
standard degree-`n` generator by the `n`th power of the restricted fraction `g / f`. -/
theorem chartGenerator_transition (n : ℕ) {f g : A} (hf : f ∈ 𝒜 1)
    (hg : g ∈ 𝒜 1) (V : (Proj 𝒜).Opens)
    (hi : V ≤ basicOpen 𝒜 f) (hj : V ≤ basicOpen 𝒜 g) :
    chartGenerator (n : ℤ) g hg V hj =
      ((Proj 𝒜).presheaf.map (homOfLE hi).op
        (awayToSection 𝒜 f (Away.mk 𝒜 hf 1 g hg))) ^ n • chartGenerator (n : ℤ) f hf V hi := by
  apply ext
  intro x
  let := x.val.isPrime
  -- Evaluate the restricted section in the homogeneous localization at the same point.
  erw [smul_apply, chartGenerator_apply, HomogeneousLocalization.val_pow,
    Proj.val_awayToSection_mk_apply, chartGenerator_apply]
  simp only [pow_one, Int.toNat_natCast, Localization.mk_pow, Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simp only [Int.toNat_neg_natCast, pow_zero, Submonoid.coe_mul, mul_one, one_mul]
  exact mul_comm _ _

/-- In degree `-n`, the `f` generator is the `g` generator times the `n`th power of the
restricted fraction `g / f`. -/
theorem chartGenerator_neg_transition (n : ℕ) {f g : A} (hf : f ∈ 𝒜 1)
    (hg : g ∈ 𝒜 1) (V : (Proj 𝒜).Opens)
    (hi : V ≤ basicOpen 𝒜 f) (hj : V ≤ basicOpen 𝒜 g) :
    chartGenerator (-(n : ℤ)) f hf V hi =
      ((Proj 𝒜).presheaf.map (homOfLE hi).op
        (awayToSection 𝒜 f (Away.mk 𝒜 hf 1 g hg))) ^ n • chartGenerator (-(n : ℤ)) g hg V hj := by
  apply ext
  intro x
  let s := ((Proj 𝒜).presheaf.map (homOfLE hi).op
    (awayToSection 𝒜 f (Away.mk 𝒜 hf 1 g hg))) ^ n
  let p := chartGenerator (n : ℤ) f hf V hi
  let p' := chartGenerator (n : ℤ) g hg V hj
  let qf := chartGenerator (-(n : ℤ)) f hf V hi
  let qg := chartGenerator (-(n : ℤ)) g hg V hj
  have hp : p'.val x = (s.val x).val * p.val x := by
    have h := congrArg (fun y ↦ y.val x) (chartGenerator_transition n hf hg V hi hj)
    rw [smul_apply] at h
    exact h
  have hqf : p.val x * qf.val x = 1 :=
    chartGenerator_apply_mul_chartGenerator_neg_apply _ _ _ _ _ x
  have hqg : p'.val x * qg.val x = 1 :=
    chartGenerator_apply_mul_chartGenerator_neg_apply _ _ _ _ _ x
  rw [smul_apply]
  calc
    qf.val x = qf.val x * (p'.val x * qg.val x) := by rw [hqg, mul_one]
    _ = (s.val x).val * (p.val x * qf.val x) * qg.val x := by rw [hp]; ring
    _ = (s.val x).val * qg.val x := by rw [hqf, mul_one]

end twistingSheaf

namespace twistingSheaf

open ProjectiveSpectrum.TwistingSheaf

variable (n : ℤ) (f : A) (hf : f ∈ 𝒜 1) (U : (Proj 𝒜).Opens)
  (hU : U ≤ basicOpen 𝒜 f)

private def chartInverse (s : Γ(twistingSheaf 𝒜 n, U)) : Γ(twistingSheaf 𝒜 0, U) :=
  ⟨s.val * (chartGenerator (-n) f hf U hU).val, by
    apply (mem_sectionsAddSubgroup_iff _).mpr
    simpa only [add_neg_cancel] using
      isLocallyFraction_mul s.property (chartGenerator (-n) f hf U hU).property⟩

private theorem chartInverse_apply (s : Γ(twistingSheaf 𝒜 n, U)) (x : U) :
    (chartInverse n f hf U hU s).val x =
      s.val x * (chartGenerator (-n) f hf U hU).val x :=
  (rfl)

/-- Multiplication by `fⁿ` trivializes the sections of `𝒪(n)` on every open contained in
the degree-one chart `D₊(f)`. -/
def chartSectionsLinearEquiv :
    Γ(Proj 𝒜, U) ≃ₗ[Γ(Proj 𝒜, U)] Γ(twistingSheaf 𝒜 n, U) where
  toFun a := a • chartGenerator n f hf U hU
  map_add' a b := add_smul a b _
  map_smul' a b := mul_smul a b _
  invFun s := (sectionsLinearEquivTwistingSheafZero 𝒜 U).symm (chartInverse n f hf U hU s)
  left_inv a := Subtype.ext <| funext fun x ↦ HomogeneousLocalization.val_injective _ <| by
    simp only [sectionsLinearEquivTwistingSheafZero_symm_apply_val U _ x,
      chartInverse_apply n f hf U hU _ x, smul_apply a _ x,
      mul_assoc, chartGenerator_apply_mul_chartGenerator_neg_apply n f hf U hU x, mul_one]
  right_inv s := ext fun x ↦ by
    simp only [smul_apply _ _ x, sectionsLinearEquivTwistingSheafZero_symm_apply_val U _ x,
      chartInverse_apply n f hf U hU s x, mul_assoc,
      mul_comm ((chartGenerator (-n) f hf U hU).val x),
      chartGenerator_apply_mul_chartGenerator_neg_apply n f hf U hU x, mul_one]

/-- In standard chart coordinates the forward map multiplies by the basis section. -/
theorem chartSectionsLinearEquiv_apply (a : Γ(Proj 𝒜, U)) :
    chartSectionsLinearEquiv n f hf U hU a = a • chartGenerator n f hf U hU :=
  (rfl)

/-- The chart trivialization sends one to the standard twisting-sheaf generator. -/
@[simp]
theorem chartSectionsLinearEquiv_one :
    chartSectionsLinearEquiv n f hf U hU 1 = chartGenerator n f hf U hU := by
  rw [chartSectionsLinearEquiv_apply, one_smul]

/-- On the chart `D₊(g)`, a homogeneous section `r` has coordinate `r/gⁿ` in the standard
trivialization of `𝒪(n)`. -/
theorem toTwistingSheaf_eq_smul_chartGenerator (n : ℕ) (r : 𝒜 n)
    {g : A} (hg : g ∈ 𝒜 1) :
    toTwistingSheaf 𝒜 rfl (basicOpen 𝒜 g) r =
      awayToSection 𝒜 g (HomogeneousLocalization.Away.mk 𝒜 hg n r
        (by simpa only [smul_eq_mul, mul_one] using r.property)) •
        chartGenerator (n : ℤ) g hg (basicOpen 𝒜 g) le_rfl := by
  apply ext
  intro x
  let := x.val.isPrime
  -- The scheme and topological-space presentations of the section domain agree only after
  -- unfolding the structure of `Proj`; `erw` crosses this presentation boundary.
  erw [smul_apply, toTwistingSheaf_apply_apply, val_awayToSection_mk_apply,
    chartGenerator_apply, Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simp [mul_comm]

/-- On an open inside the chart `D₊(f)` of an element `f` of degree one, the section `f / 1` of
`𝒪(1)` is the standard basis section. -/
theorem toTwistingSheaf_eq_chartGenerator_one :
    toTwistingSheaf 𝒜 Nat.cast_one U ⟨f, hf⟩ = chartGenerator 1 f hf U hU := by
  refine ext fun x ↦ ?_
  let := x.val.isPrime
  rw [toTwistingSheaf_apply_apply, chartGenerator_apply]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simp

/-- On the chart of a degree-one element, its section multiplied by a normalized fraction is
the section of the numerator. -/
theorem awayMk_smul_toTwistingSheaf_one (i j : 𝒜 1) :
    awayToSection 𝒜 (i : A) (Away.mk 𝒜 i.property 1 j (by simp)) •
      toTwistingSheaf 𝒜 Nat.cast_one (basicOpen 𝒜 (i : A)) i =
        toTwistingSheaf 𝒜 Nat.cast_one (basicOpen 𝒜 (i : A)) j := by
  rw [toTwistingSheaf_eq_chartGenerator_one (hU := le_rfl)]
  exact (toTwistingSheaf_eq_smul_chartGenerator 1 j i.property).symm

/-- The forward chart coordinate map is multiplication by `fⁿ` in each localization. -/
@[simp]
theorem chartSectionsLinearEquiv_apply_apply (a : Γ(Proj 𝒜, U)) (x : U) :
    (chartSectionsLinearEquiv n f hf U hU a).val x =
      (a.val x).val * (chartGenerator n f hf U hU).val x :=
  (rfl)

/-- The inverse chart coordinate is multiplication by `f⁻ⁿ` in the localizations. -/
@[simp]
theorem chartSectionsLinearEquiv_symm_apply_val (s : Γ(twistingSheaf 𝒜 n, U)) (x : U) :
    (((chartSectionsLinearEquiv n f hf U hU).symm s).val x).val =
      s.val x * (chartGenerator (-n) f hf U hU).val x :=
  sectionsLinearEquivTwistingSheafZero_symm_apply_val _ _ _

/-- The chart coordinate isomorphisms commute with restriction to smaller opens. -/
theorem res_chartSectionsLinearEquiv {V : (Proj 𝒜).Opens} (i : V ⟶ U)
    (a : Γ(Proj 𝒜, U)) :
    (twistingSheaf 𝒜 n).presheaf.map i.op (chartSectionsLinearEquiv n f hf U hU a) =
      chartSectionsLinearEquiv n f hf V (i.le.trans hU) ((Proj 𝒜).presheaf.map i.op a) :=
  (rfl)

/-- The twisting sheaf `𝒪(n)` is trivial on the standard open of a degree-one element,
for every integer `n`. -/
def chartIso :
    SheafOfModules.unit ((Proj 𝒜).ringCatSheaf.over U) ≅
      (twistingSheaf 𝒜 n).over U :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso <| PresheafOfModules.isoMk
    (fun V ↦ (chartSectionsLinearEquiv n f hf V.unop.left (V.unop.hom.le.trans hU)).toModuleIso)
    (fun _ _ _ ↦ rfl)

/-- On each smaller open the standard sheaf trivialization is multiplication by `fⁿ`. -/
theorem chartIso_hom_app_apply
    (V : Over U) (a : Γ(Proj 𝒜, V.left)) :
    (chartIso n f hf U hU).hom.val.app (Opposite.op V) a =
      chartSectionsLinearEquiv n f hf V.left (V.hom.le.trans hU) a :=
  (rfl)

/-- The inverse standard sheaf trivialization gives the chart coordinate of a section. -/
theorem chartIso_inv_app_apply
    (V : Over U) (s : Γ(twistingSheaf 𝒜 n, V.left)) :
    (chartIso n f hf U hU).inv.val.app (Opposite.op V) s =
      (chartSectionsLinearEquiv n f hf V.left (V.hom.le.trans hU)).symm s :=
  (rfl)

/-- The standard sheaf trivialization multiplies values by `fⁿ`. -/
@[simp]
theorem chartIso_hom_app_apply_apply
    (V : Over U) (a : Γ(Proj 𝒜, V.left)) (x : V.left) :
    ((chartIso n f hf U hU).hom.val.app (Opposite.op V) a).val x =
      (a.val x).val * (chartGenerator n f hf V.left (V.hom.le.trans hU)).val x :=
  (rfl)

/-- The inverse standard sheaf trivialization multiplies values by `f⁻ⁿ`. -/
@[simp]
theorem chartIso_inv_app_apply_val
    (V : Over U) (s : Γ(twistingSheaf 𝒜 n, V.left)) (x : V.left) :
    (((chartIso n f hf U hU).inv.val.app (Opposite.op V) s).val x).val =
      s.val x * (chartGenerator (-n) f hf V.left (V.hom.le.trans hU)).val x :=
  chartSectionsLinearEquiv_symm_apply_val n f hf V.left (V.hom.le.trans hU) s x

/-- The chart morphism that takes the standard twisting-sheaf generator to a given section. -/
def chartHom {M : (Proj 𝒜).Modules} (s : Γ(M, U)) :
    (twistingSheaf 𝒜 n).over U ⟶ M.over U :=
  (chartIso n f hf U hU).inv ≫
    (M.over U).unitHomEquiv.symm ((M.overSectionsEquiv U).symm s)

/-- The chart morphism sends a section to its chart coordinate times the restricted target
section. -/
theorem chartHom_app {M : (Proj 𝒜).Modules} (s : Γ(M, U))
    (V : Over U) (a : Γ(twistingSheaf 𝒜 n, V.left)) :
    (chartHom n f hf U hU s).val.app (op V) a =
      (chartSectionsLinearEquiv n f hf V.left (V.hom.le.trans hU)).symm a •
        M.val.map V.hom.op s := by
  -- Evaluating the composite on the slice keeps the coefficient restrictions fixed.
  change ((M.over U).unitHomEquiv.symm ((M.overSectionsEquiv U).symm s)).val.app (op V)
    ((chartIso n f hf U hU).inv.val.app (op V) a) = _
  rw [chartIso_inv_app_apply]
  exact TauCeti.SheafOfModules.unitHomEquiv_symm_overSectionsEquiv_symm_val_app s V _

/-- The standard twisting-sheaf generator maps to the restriction of the chosen section. -/
@[simp]
theorem chartHom_app_chartGenerator {M : (Proj 𝒜).Modules} (s : Γ(M, U)) (V : Over U) :
    (chartHom n f hf U hU s).val.app (op V)
        (chartGenerator n f hf V.left (V.hom.le.trans hU)) =
      M.val.map V.hom.op s := by
  rw [chartHom_app]
  rw [← chartSectionsLinearEquiv_one n f hf V.left (V.hom.le.trans hU),
    LinearEquiv.symm_apply_apply, one_smul]

end twistingSheaf

/-- All integer twists are invertible if the standard opens of a family of degree-one
elements cover `Proj`. -/
theorem isInvertible_twistingSheaf_of_iSup_eq_top {ι : Type*} (f : ι → A)
    (hf : ∀ i, f i ∈ 𝒜 1) (hcover : ⨆ i, basicOpen 𝒜 (f i) = ⊤) (n : ℤ) :
    TauCeti.SheafOfModules.IsInvertible (R := (Proj 𝒜).ringCatSheaf) (twistingSheaf 𝒜 n) := by
  have hdegree (a : Set.range f) : (a : A) ∈ 𝒜 1 := by
    obtain ⟨_, i, rfl⟩ := a
    exact hf i
  have htop : ⨆ a : Set.range f, basicOpen 𝒜 (a : A) = ⊤ :=
    (iSup_range' (basicOpen 𝒜) f).trans hcover
  exact (TauCeti.AlgebraicGeometry.SheafOfModules.LocalTrivializations.ofIsOpenCover (Proj 𝒜)
    (fun a : Set.range f ↦ basicOpen 𝒜 (a : A)) (IsOpenCover.mk htop)
    (fun a ↦ twistingSheaf.chartIso n (a : A) (hdegree a)
      (basicOpen 𝒜 (a : A)) le_rfl)).isInvertible

end AlgebraicGeometry.Proj

namespace TauCeti.SymmetricAlgebra

variable (R M : Type u) [CommRing R] [AddCommMonoid M] [Module R M]

/-- Every integer twisting sheaf on the projective spectrum of a symmetric algebra is
invertible, over an arbitrary commutative base ring. -/
instance isInvertible_twistingSheaf (n : ℤ) :
    TauCeti.SheafOfModules.IsInvertible
      (R := (AlgebraicGeometry.Proj (homogeneousSubmodule R M)).ringCatSheaf)
      (AlgebraicGeometry.Proj.twistingSheaf (homogeneousSubmodule R M) n) :=
  AlgebraicGeometry.Proj.isInvertible_twistingSheaf_of_iSup_eq_top
    (_root_.SymmetricAlgebra.ι R M)
    (ι_mem_homogeneousSubmodule R M)
    (iSup_basicOpen_ι_eq_top R M id (by simp)) n

end TauCeti.SymmetricAlgebra
