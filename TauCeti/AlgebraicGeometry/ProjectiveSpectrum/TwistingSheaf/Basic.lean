/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# The twisting sheaves `𝒪(n)` on `Proj`

Let `A = ⨁ᵢ 𝒜 i` be an `ℕ`-graded commutative ring and `n ∈ ℤ`. The *twisting sheaf* `𝒪(n)` on
`Proj A` is the sheaf of `𝒪_{Proj A}`-modules associated with the shifted graded module `A(n)`,
`A(n)ᵢ = A_{n + i}`. We realise it concretely: a section of `𝒪(n)` over an open `U` is a
dependent function sending each point `x ∈ U` to an element of the localization `A_x` of `A` at
the homogeneous prime `x`, which is locally a fraction `r / s` with `r` and `s` homogeneous, `s`
invertible nearby, and `deg r = deg s + n`. For `n = 0` this recovers the structure sheaf
(`AlgebraicGeometry.Proj.unitIsoTwistingSheafZero`).

The construction is adapted from Mathlib's
`Mathlib/AlgebraicGeometry/ProjectiveSpectrum/StructureSheaf.lean` (Jujian Zhang), which builds the
structure sheaf `AlgebraicGeometry.ProjectiveSpectrum.Proj.structureSheaf` through the same
sequence `IsFraction`, `isFractionPrelocal`, `isLocallyFraction` and `subsheafToTypes`. Where
Mathlib then passes to a presheaf of commutative rings
(`AlgebraicGeometry.ProjectiveSpectrum.StructureSheaf.structurePresheafInCommRing`), the
construction here uses a presheaf of abelian groups, and the passage to a presheaf of modules via
`PresheafOfModules.ofPresheaf` follows `AlgebraicGeometry.moduleStructurePresheaf` in Mathlib's
`Mathlib/AlgebraicGeometry/StructureSheaf.lean` (Johan Commelin, Kim Morrison, Andrew Yang).

The fractions `r / s` form sections `AlgebraicGeometry.Proj.twistingSheaf.const`, and the
difference of two of them is again a fraction
(`AlgebraicGeometry.Proj.twistingSheaf.const_sub_const`). Every section
of `𝒪(n)` is, near each point, such a fraction on a standard open `D₊(g)` with `g` of positive
degree (`AlgebraicGeometry.Proj.twistingSheaf.locally_const_basicOpen`).

We also define the components `A_j → Γ(U, 𝒪(j))`, `r ↦ r / 1`, of the graded map
`A → ⨁ₙ Γ(Proj A, 𝒪(n))` (`AlgebraicGeometry.Proj.toTwistingSheaf`); on `D₊(f)` the function
`g / f` carries `f / 1` to `g / 1`
(`AlgebraicGeometry.Proj.awayToSection_mk_smul_toTwistingSheaf`), and more generally `g / fᵏ`
carries `fᵏ / 1` to `g / 1` (`AlgebraicGeometry.Proj.awayToSection_mk_smul_toTwistingSheaf_pow`).
Over each open `U`, we define
the `Γ(U, 𝒪)`-bilinear multiplication `Γ(U, 𝒪(m)) × Γ(U, 𝒪(n)) → Γ(U, 𝒪(m + n))` of sections,
compatible with restriction (`AlgebraicGeometry.Proj.twistingSheaf.mul`); these are the
ingredients of `𝒪(n) ≅ 𝒪(1)^{⊗ n}` when `A` is generated in degree one.

## Main definitions

* `AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.isLocallyFraction 𝒜 n`: the local predicate
  of being locally a fraction of degree `n`.
* `AlgebraicGeometry.Proj.twistingSheaf 𝒜 n`: the twisting sheaf `𝒪(n)` as an
  `𝒪_{Proj A}`-module.
* `AlgebraicGeometry.Proj.twistingSheaf.const`: the section `r / s` of `𝒪(n)` over an open on
  which the homogeneous element `s` does not vanish.
* `AlgebraicGeometry.Proj.toTwistingSheaf`: the map `A_j → Γ(U, 𝒪(n))`, `r ↦ r / 1`, for
  `j = n`.
* `AlgebraicGeometry.Proj.twistingSheaf.mul`: the `Γ(U, 𝒪)`-bilinear multiplication
  `Γ(U, 𝒪(m)) × Γ(U, 𝒪(n)) → Γ(U, 𝒪(m + n))`.
* `AlgebraicGeometry.Proj.unitIsoTwistingSheafZero`: the isomorphism `𝒪_{Proj A} ≅ 𝒪(0)`.

## References

* R. Hartshorne, *Algebraic Geometry*, Section II.5, the definition of `𝒪_X(n)`.
* [Stacks, Section 27.8, Proj of a graded ring](https://stacks.math.columbia.edu/tag/01M3)
-/

@[expose] public section

noncomputable section

namespace AlgebraicGeometry

open TopCat TopologicalSpace CategoryTheory

universe u

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

namespace ProjectiveSpectrum

namespace TwistingSheaf

/-- The localization of `A` at the homogeneous prime ideal of a point of `Proj A`: the stalks of
all twisting sheaves embed into it. -/
abbrev Localizations (x : ProjectiveSpectrum 𝒜) : Type u :=
  Localization.AtPrime x.asHomogeneousIdeal.toIdeal

variable {𝒜} in
/-- A dependent function on an open `U` is a *fraction of degree `n`* if it is a fixed fraction
`r / s` with `r` and `s` homogeneous, `deg r = deg s + n` and `s` outside every point of `U`. -/
def IsFraction (n : ℤ) {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (f : ∀ x : U, Localizations 𝒜 x.val) : Prop :=
  ∃ (i j : ℕ) (_ : (j : ℤ) = i + n) (r : 𝒜 j) (s : 𝒜 i)
    (s_nin : ∀ x : U, (s : A) ∉ x.val.asHomogeneousIdeal.toIdeal),
    ∀ x : U, f x = Localization.mk (r : A) ⟨s, s_nin x⟩

/-- Being a fraction of degree `n` is preserved by restriction to smaller opens. -/
def isFractionPrelocal (n : ℤ) :
    PrelocalPredicate fun x : ProjectiveSpectrum.top 𝒜 ↦ Localizations 𝒜 x where
  pred f := IsFraction n f
  res := by rintro V U i f ⟨a, b, h, r, s, hs, w⟩; exact ⟨a, b, h, r, s, (hs <| i ·), (w <| i ·)⟩

/-- The local predicate of being locally a fraction of degree `n`; the sections of the twisting
sheaf `𝒪(n)` are the dependent functions satisfying it. -/
def isLocallyFraction (n : ℤ) :
    LocalPredicate fun x : ProjectiveSpectrum.top 𝒜 ↦ Localizations 𝒜 x :=
  (isFractionPrelocal 𝒜 n).sheafify

variable {𝒜}

/-- The zero function is locally a fraction of every degree. -/
theorem isLocallyFraction_zero (n : ℤ) (U : Opens (ProjectiveSpectrum.top 𝒜)) :
    (isLocallyFraction 𝒜 n).pred (0 : ∀ x : U, Localizations 𝒜 x.val) := fun x ↦ by
  -- the denominator must have degree at least `-n`, so that the numerator `0` has degree `≥ 0`
  obtain ⟨i, hi, s, hs, hsx⟩ := x.val.exists_le_mem_notMem (-n).toNat
  refine ⟨U ⊓ ProjectiveSpectrum.basicOpen 𝒜 s, ⟨x.property, hsx⟩, homOfLE inf_le_left, i,
    (i + n).toNat, by omega, 0, ⟨s, hs⟩, fun y ↦ y.property.2, fun y ↦ ?_⟩
  exact (Localization.mk_zero _).symm

/-- The sum of two local fractions of degree `n` is a local fraction of degree `n`. -/
theorem isLocallyFraction_add {n : ℤ} {U : Opens (ProjectiveSpectrum.top 𝒜)}
    {f g : ∀ x : U, Localizations 𝒜 x.val} (hf : (isLocallyFraction 𝒜 n).pred f)
    (hg : (isLocallyFraction 𝒜 n).pred g) : (isLocallyFraction 𝒜 n).pred (f + g) := by
  intro x
  obtain ⟨Va, ma, ia, ia', ja, hja, ra, sa, hsa, wa⟩ := hf x
  obtain ⟨Vb, mb, ib, ib', jb, hjb, rb, sb, hsb, wb⟩ := hg x
  refine ⟨Va ⊓ Vb, ⟨ma, mb⟩, Opens.infLELeft _ _ ≫ ia, ia' + ib', ja + ib', by push_cast; omega,
    ⟨sb * ra + sa * rb, add_mem
        (by simpa [add_comm] using SetLike.mul_mem_graded sb.property ra.property)
      (by convert SetLike.mul_mem_graded sa.property rb.property using 2; omega)⟩,
    ⟨sa * sb, SetLike.mul_mem_graded sa.property sb.property⟩,
    fun y ↦ y.val.isPrime.mul_notMem (hsa ⟨y.val, y.property.1⟩) (hsb ⟨y.val, y.property.2⟩),
    fun y ↦ ?_⟩
  refine (congrArg₂ (· + ·) (wa ⟨y.val, y.property.1⟩) (wb ⟨y.val, y.property.2⟩)).trans ?_
  rw [Localization.add_mk, add_comm]
  -- both sides now have the same numerator, and the denominators `⟨sa, _⟩ * ⟨sb, _⟩` and
  -- `⟨sa * sb, _⟩` agree by `Submonoid.mk_mul_mk`, which `congr 1` closes
  congr 1

/-- The negative of a local fraction of degree `n` is a local fraction of degree `n`. -/
theorem isLocallyFraction_neg {n : ℤ} {U : Opens (ProjectiveSpectrum.top 𝒜)}
    {f : ∀ x : U, Localizations 𝒜 x.val} (hf : (isLocallyFraction 𝒜 n).pred f) :
    (isLocallyFraction 𝒜 n).pred (-f) := by
  intro x
  obtain ⟨V, m, i, a, b, h, r, s, hs, w⟩ := hf x
  exact ⟨V, m, i, a, b, h, -r, s, hs, fun y ↦
    (congrArg Neg.neg (w y)).trans (Localization.neg_mk _ _)⟩

/-- The product of a local fraction of degree `m` and a local fraction of degree `n` is a local
fraction of degree `m + n`. -/
theorem isLocallyFraction_mul {m n : ℤ} {U : Opens (ProjectiveSpectrum.top 𝒜)}
    {f g : ∀ x : U, Localizations 𝒜 x.val} (hf : (isLocallyFraction 𝒜 m).pred f)
    (hg : (isLocallyFraction 𝒜 n).pred g) : (isLocallyFraction 𝒜 (m + n)).pred (f * g) := by
  intro x
  obtain ⟨Va, ma, ia, ia', ja, hja, ra, sa, hsa, wa⟩ := hf x
  obtain ⟨Vb, mb, ib, ib', jb, hjb, rb, sb, hsb, wb⟩ := hg x
  refine ⟨Va ⊓ Vb, ⟨ma, mb⟩, Opens.infLELeft _ _ ≫ ia, ia' + ib', ja + jb, by push_cast; omega,
    ⟨ra * rb, SetLike.mul_mem_graded ra.property rb.property⟩, ⟨sa * sb,
        SetLike.mul_mem_graded sa.property sb.property⟩,
    fun y ↦ y.val.isPrime.mul_notMem (hsa ⟨y.val, y.property.1⟩) (hsb ⟨y.val, y.property.2⟩),
    fun y ↦ ?_⟩
  exact (congrArg₂ (· * ·) (wa ⟨y.val, y.property.1⟩) (wb ⟨y.val, y.property.2⟩)).trans
      (Localization.mk_mul ..)

/-- Sections of the structure sheaf of `Proj`, viewed in the localizations, are local fractions
of degree `0`. -/
theorem isLocallyFraction_val {U : Opens (ProjectiveSpectrum.top 𝒜)} (a : Γ(Proj 𝒜, U)) :
    (isLocallyFraction 𝒜 0).pred fun x ↦ (a.val x).val := by
  intro x
  obtain ⟨V, m, i, j, r, s, hs, w⟩ := a.property x
  exact ⟨V, m, i, j, j, by simp, r, s, hs, fun y ↦
    (congrArg HomogeneousLocalization.val (w y)).trans (HomogeneousLocalization.val_mk _)⟩

/-- Conversely, a local fraction of degree `0` takes values in the homogeneous localizations. -/
theorem exists_val_eq {U : Opens (ProjectiveSpectrum.top 𝒜)}
    {f : ∀ x : U, Localizations 𝒜 x.val} (hf : (isLocallyFraction 𝒜 0).pred f) (x : U) :
    ∃ a : HomogeneousLocalization 𝒜 _, a.val = f x := by
  obtain ⟨V, m, i, a, b, h, r, s, hs, w⟩ := hf x
  obtain rfl : b = a := by omega
  exact ⟨.mk ⟨b, r, s, hs ⟨x, m⟩⟩, (HomogeneousLocalization.val_mk _).trans (w ⟨x, m⟩).symm⟩

variable (𝒜) in
/-- The local fractions of degree `n` on `U`, as an additive subgroup of all dependent functions
into the localizations. -/
def sectionsAddSubgroup (n : ℤ) (U : Opens (ProjectiveSpectrum.top 𝒜)) :
    AddSubgroup (∀ x : U, Localizations 𝒜 x.val) where
  carrier := {f | (isLocallyFraction 𝒜 n).pred f}
  zero_mem' := isLocallyFraction_zero n U
  add_mem' := isLocallyFraction_add
  neg_mem' := isLocallyFraction_neg

/-- Membership in the section subgroup is the local-fraction predicate. -/
theorem mem_sectionsAddSubgroup_iff {n : ℤ} {U : Opens (ProjectiveSpectrum.top 𝒜)}
    (f : ∀ x : U, Localizations 𝒜 x.val) :
    f ∈ sectionsAddSubgroup 𝒜 n U ↔ (isLocallyFraction 𝒜 n).pred f :=
  (Iff.rfl)

/-- Sections of the structure sheaf of `Proj` act on local fractions of degree `n` pointwise,
through the inclusions `A_{(x)} → A_x` of the homogeneous localizations. -/
instance sectionsAddSubgroup.smul (n : ℤ) (U : Opens (ProjectiveSpectrum.top 𝒜)) :
    SMul Γ(Proj 𝒜, U) (sectionsAddSubgroup 𝒜 n U) where
  smul a f := ⟨fun x ↦ (a.val x).val * f.val x, by
    have := isLocallyFraction_mul (isLocallyFraction_val a) f.property
    rw [zero_add] at this
    exact this⟩

/-- The local fractions of degree `n` on `U` form a module over the sections of the structure
sheaf of `Proj` on `U`. -/
instance sectionsAddSubgroup.module (n : ℤ) (U : Opens (ProjectiveSpectrum.top 𝒜)) :
    Module Γ(Proj 𝒜, U) (sectionsAddSubgroup 𝒜 n U) where
  one_smul f := Subtype.ext <| funext fun x ↦
    (congrArg (· * f.val x) HomogeneousLocalization.val_one).trans (one_mul _)
  mul_smul _ _ f := Subtype.ext <| funext fun x ↦
    (congrArg (· * f.val x) (HomogeneousLocalization.val_mul _ _)).trans (mul_assoc _ _ _)
  smul_zero _ := Subtype.ext <| funext fun _ ↦ mul_zero _
  smul_add _ _ _ := Subtype.ext <| funext fun _ ↦ mul_add _ _ _
  add_smul _ _ f := Subtype.ext <| funext fun x ↦
    (congrArg (· * f.val x) (HomogeneousLocalization.val_add _ _)).trans (add_mul _ _ _)
  zero_smul f := Subtype.ext <| funext fun x ↦
    (congrArg (· * f.val x) HomogeneousLocalization.val_zero).trans (zero_mul _)

variable (𝒜)

/-- The twisting sheaf `𝒪(n)` as a sheaf of types: the subsheaf of dependent functions into the
localizations which are locally fractions of degree `n`. -/
def twistingSheafInType (n : ℤ) : Sheaf (Type u) (ProjectiveSpectrum.top 𝒜) :=
  subsheafToTypes (isLocallyFraction 𝒜 n)

/-- The twisting sheaf `𝒪(n)` as a presheaf of abelian groups. -/
def twistingPresheafInAb (n : ℤ) : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ ⥤ Ab.{u} where
  obj U := AddCommGrpCat.of (sectionsAddSubgroup 𝒜 n U.unop)
  map i := AddCommGrpCat.ofHom
    { toFun f := ⟨fun x ↦ f.val (i.unop x), (isLocallyFraction 𝒜 n).res i.unop f.val f.property⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The twisting sheaf `𝒪(n)` as a presheaf of modules over the structure sheaf of `Proj`. -/
def twistingPresheaf (n : ℤ) : PresheafOfModules.{u} (Proj 𝒜).ringCatSheaf.obj :=
  letI (U : (Proj 𝒜).Opensᵒᵖ) :
      Module ((Proj 𝒜).ringCatSheaf.obj.obj U) ((twistingPresheafInAb 𝒜 n).obj U) :=
    sectionsAddSubgroup.module n U.unop
  .ofPresheaf (twistingPresheafInAb 𝒜 n) fun _ _ _ _ _ ↦ rfl

end TwistingSheaf

end ProjectiveSpectrum

open ProjectiveSpectrum.TwistingSheaf

namespace Proj

/-- The **twisting sheaf** `𝒪(n)` on `Proj A`, for `n ∈ ℤ`: the sheaf of `𝒪_{Proj A}`-modules
whose sections over `U` are the dependent functions `x ↦ f x ∈ A_x` on `U` which are locally
fractions `r / s` of homogeneous elements with `deg r = deg s + n`. -/
def twistingSheaf (n : ℤ) : (Proj 𝒜).Modules where
  val := twistingPresheaf 𝒜 n
  isSheaf := (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) _).2
    (twistingSheafInType 𝒜 n).property

namespace twistingSheaf

variable {𝒜} {n : ℤ} {U V : (Proj 𝒜).Opens}

/-- A section of `𝒪(n)` is determined by its values in the localizations. -/
@[ext]
theorem ext {s t : Γ(twistingSheaf 𝒜 n, U)} (h : ∀ x : U, s.val x = t.val x) : s = t :=
  Subtype.ext (funext h)

/-- Restriction of sections of `𝒪(n)` is restriction of the underlying functions. -/
@[simp]
theorem res_apply (i : V ⟶ U) (s : Γ(twistingSheaf 𝒜 n, U)) (x : V) :
    ((twistingSheaf 𝒜 n).presheaf.map i.op s).val x = s.val (i x) :=
  (rfl)

/-- The zero section of `𝒪(n)` has value `0` at every point. -/
@[simp]
theorem zero_apply (x : U) : (0 : Γ(twistingSheaf 𝒜 n, U)).val x = 0 :=
  (rfl)

/-- Sections of `𝒪(n)` are added pointwise. -/
@[simp]
theorem add_apply (s t : Γ(twistingSheaf 𝒜 n, U)) (x : U) : (s + t).val x = s.val x + t.val x :=
  (rfl)

/-- Sections of `𝒪(n)` are negated pointwise. -/
@[simp]
theorem neg_apply (s : Γ(twistingSheaf 𝒜 n, U)) (x : U) : (-s).val x = -s.val x :=
  (rfl)

/-- Sections of `𝒪(n)` are subtracted pointwise. -/
@[simp]
theorem sub_apply (s t : Γ(twistingSheaf 𝒜 n, U)) (x : U) : (s - t).val x = s.val x - t.val x :=
  (rfl)

/-- Finite sums of sections of `𝒪(n)` are computed pointwise. -/
@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (t : ι → Γ(twistingSheaf 𝒜 n, U)) (x : U) :
    (∑ i ∈ s, t i).val x = ∑ i ∈ s, (t i).val x :=
  map_sum ((Pi.evalAddMonoidHom _ x).comp (sectionsAddSubgroup 𝒜 n U).subtype) t s

/-- Sections of the structure sheaf act on sections of `𝒪(n)` pointwise, through the inclusions
`A_{(x)} → A_x` of the homogeneous localizations. -/
@[simp]
theorem smul_apply (a : Γ(Proj 𝒜, U)) (s : Γ(twistingSheaf 𝒜 n, U)) (x : U) :
    (a • s).val x = (a.val x).val * s.val x :=
  (rfl)

/-- The section `r / s` of `𝒪(n)` on an open `U` on which the homogeneous element `s` does not
vanish, for homogeneous `r` and `s` with `deg r = deg s + n`. -/
def const {i j : ℕ} (h : (j : ℤ) = i + n) (r s : A) (hr : r ∈ 𝒜 j) (hs : s ∈ 𝒜 i)
    (U : (Proj 𝒜).Opens) (hU : U ≤ basicOpen 𝒜 s) : Γ(twistingSheaf 𝒜 n, U) :=
  ⟨fun x ↦ Localization.mk r ⟨s, hU x.property⟩, fun x ↦ ⟨U, x.property, 𝟙 U, i, j, h, ⟨r, hr⟩, ⟨s,
      hs⟩,
    fun y ↦ hU y.property, fun _ ↦ rfl⟩⟩

/-- The value of the section `r / s` at a point `x` is the fraction `r / s` in the
localization at `x`. -/
@[simp]
theorem const_apply {i j : ℕ} (h : (j : ℤ) = i + n) (r s : A) (hr : r ∈ 𝒜 j) (hs : s ∈ 𝒜 i)
    (hU : U ≤ basicOpen 𝒜 s) (x : U) :
    (const h r s hr hs U hU).val x = Localization.mk r ⟨s, hU x.property⟩ :=
  (rfl)

/-- The restriction of the section `r / s` to a smaller open is the section `r / s` there. -/
@[simp]
theorem res_const {i j : ℕ} (h : (j : ℤ) = i + n) (r s : A) (hr : r ∈ 𝒜 j) (hs : s ∈ 𝒜 i)
    (hU : U ≤ basicOpen 𝒜 s) (iVU : V ⟶ U) :
    (twistingSheaf 𝒜 n).presheaf.map iVU.op (const h r s hr hs U hU) =
      const h r s hr hs V (iVU.le.trans hU) :=
  (rfl)

/-- The section `0 / s` is the zero section. -/
@[simp]
theorem const_zero {i j : ℕ} (h : (j : ℤ) = i + n) (s : A) (hr : (0 : A) ∈ 𝒜 j) (hs : s ∈ 𝒜 i)
    (hU : U ≤ basicOpen 𝒜 s) : const h 0 s hr hs U hU = 0 :=
  ext fun _ ↦ Localization.mk_zero _

/-- The negative of the section `r / s` is the section `(-r) / s`. -/
@[simp]
theorem neg_const {i j : ℕ} (h : (j : ℤ) = i + n) (r s : A) (hr : r ∈ 𝒜 j) (hs : s ∈ 𝒜 i)
    (hU : U ≤ basicOpen 𝒜 s) : -const h r s hr hs U hU = const h (-r) s (neg_mem hr) hs U hU :=
  ext fun _ ↦ Localization.neg_mk _ _

/-- Sections `r / s` and `r' / s` with the same denominator add up to `(r + r') / s`. -/
@[simp]
theorem const_add {i j : ℕ} (h : (j : ℤ) = i + n) (r r' s : A) (hr : r ∈ 𝒜 j) (hr' : r' ∈ 𝒜 j)
    (hs : s ∈ 𝒜 i) (hU : U ≤ basicOpen 𝒜 s) :
    const h r s hr hs U hU + const h r' s hr' hs U hU =
      const h (r + r') s (add_mem hr hr') hs U hU :=
  ext fun _ ↦ Localization.add_mk_self _ _ _

/-- The difference of the sections `r / s` and `r' / s'` is `(s' * r - s * r') / (s * s')`. -/
theorem const_sub_const {i j i' j' : ℕ} (h : (j : ℤ) = i + n) (h' : (j' : ℤ) = i' + n)
    {r s r' s' : A} (hr : r ∈ 𝒜 j) (hs : s ∈ 𝒜 i) (hr' : r' ∈ 𝒜 j') (hs' : s' ∈ 𝒜 i')
    (hU : U ≤ basicOpen 𝒜 s) (hU' : U ≤ basicOpen 𝒜 s') :
    const h r s hr hs U hU - const h' r' s' hr' hs' U hU' =
      const (i := i + i') (j := i' + j) (by push_cast; omega) (s' * r - s * r') (s * s')
        (sub_mem (SetLike.mul_mem_graded hs' hr)
          (by convert SetLike.mul_mem_graded hs hr' using 2; omega))
        (SetLike.mul_mem_graded hs hs') U
        (fun x hx ↦ by simpa [basicOpen_mul] using And.intro (hU hx) (hU' hx)) :=
  ext fun _ ↦ Localization.sub_mk ..

/-- The sections `r / s` and `r' / s'` agree if `s' * r = s * r'`. -/
theorem const_ext {i j i' j' : ℕ} {h : (j : ℤ) = i + n} {h' : (j' : ℤ) = i' + n} {r s r' s' : A}
    {hr : r ∈ 𝒜 j} {hs : s ∈ 𝒜 i} {hr' : r' ∈ 𝒜 j'} {hs' : s' ∈ 𝒜 i'} {hU : U ≤ basicOpen 𝒜 s}
    {hU' : U ≤ basicOpen 𝒜 s'} (e : s' * r = s * r') :
    const h r s hr hs U hU = const h' r' s' hr' hs' U hU' :=
  ext fun _ ↦ Localization.mk_eq_mk_iff.2 (Localization.r_of_eq e)

/-- Every section of `𝒪(n)` is locally of the form `r / s`. -/
theorem exists_const (s : Γ(twistingSheaf 𝒜 n, U)) (x : Proj 𝒜) (hx : x ∈ U) :
    ∃ (V : (Proj 𝒜).Opens) (_ : x ∈ V) (iVU : V ⟶ U) (i j : ℕ) (h : (j : ℤ) = i + n)
      (r t : A) (hr : r ∈ 𝒜 j) (ht : t ∈ 𝒜 i) (hV : V ≤ basicOpen 𝒜 t),
      (twistingSheaf 𝒜 n).presheaf.map iVU.op s = const h r t hr ht V hV := by
  obtain ⟨V, hxV, iVU, i, j, h, r, t, ht, w⟩ := s.property ⟨x, hx⟩
  exact ⟨V, hxV, iVU, i, j, h, r, t, r.property, t.property, fun y hy ↦ ht ⟨y, hy⟩, ext fun y ↦ w y⟩

/-- Every section of `𝒪(n)` is, near each point `x`, a fraction `r / g` on a standard open
`D₊(g)` containing `x`, with `g` homogeneous of positive degree. -/
theorem locally_const_basicOpen (s : Γ(twistingSheaf 𝒜 n, U)) (x : Proj 𝒜) (hx : x ∈ U) :
    ∃ (i j : ℕ) (h : (j : ℤ) = i + n) (r g : A) (hr : r ∈ 𝒜 j) (hg : g ∈ 𝒜 i)
      (iU : basicOpen 𝒜 g ⟶ U), 0 < i ∧ x ∈ basicOpen 𝒜 g ∧
        (twistingSheaf 𝒜 n).presheaf.map iU.op s = const h r g hr hg _ le_rfl := by
  obtain ⟨V, hxV, iVU, i, j, h, r, t, hr, ht, hV, hs⟩ := exists_const s x hx
  -- a standard open `D₊(a) ∋ x` inside `V`, and a homogeneous component `aₘ` of `a` not in `x`
  obtain ⟨_, ⟨a, rfl⟩, hxa, haV⟩ := Opens.isBasis_iff_nbhd.1 (isBasis_basicOpen 𝒜) hxV
  obtain ⟨m, hm⟩ : ∃ m, x ∈ basicOpen 𝒜 (GradedRing.proj 𝒜 m a) := by
    simpa [basicOpen_eq_iSup_proj 𝒜 a] using hxa
  -- a homogeneous element `p` of positive degree not in `x`
  obtain ⟨l, hl, p, hp, hpx⟩ := x.exists_le_mem_notMem 1
  have hg : t * GradedRing.proj 𝒜 m a * p ∈ 𝒜 (i + m + l) :=
    SetLike.mul_mem_graded (SetLike.mul_mem_graded ht (SetLike.coe_mem _)) hp
  have hgV : basicOpen 𝒜 (t * GradedRing.proj 𝒜 m a * p) ≤ V := fun y hy ↦ by
    simp only [basicOpen_mul, Opens.mem_inf] at hy
    exact haV ((basicOpen_eq_iSup_proj 𝒜 a).ge (Opens.mem_iSup.2 ⟨m, hy.1.2⟩))
  refine ⟨i + m + l, j + m + l, by push_cast; omega, r * GradedRing.proj 𝒜 m a * p, _,
    SetLike.mul_mem_graded (SetLike.mul_mem_graded hr (SetLike.coe_mem _)) hp, hg,
    homOfLE hgV ≫ iVU, by omega, ?_, ?_⟩
  · simpa [basicOpen_mul] using ⟨⟨hV hxV, hm⟩, hpx⟩
  · rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hs, res_const]
    exact const_ext (by ring)

variable (𝒜 U) in
/-- The multiplication `Γ(U, 𝒪(m)) × Γ(U, 𝒪(n)) → Γ(U, 𝒪(m + n))`, bilinear over the sections of
the structure sheaf: sections are multiplied pointwise in the localizations. -/
def mul (m n : ℤ) :
    Γ(twistingSheaf 𝒜 m, U) →ₗ[Γ(Proj 𝒜, U)] Γ(twistingSheaf 𝒜 n, U) →ₗ[Γ(Proj 𝒜, U)]
      Γ(twistingSheaf 𝒜 (m + n), U) :=
  LinearMap.mk₂ Γ(Proj 𝒜, U) (fun s t ↦ ⟨s.val * t.val, isLocallyFraction_mul s.property
      t.property⟩)
    (fun _ _ _ ↦ ext fun _ ↦ add_mul _ _ _)
    (fun _ _ _ ↦ ext fun _ ↦ mul_assoc _ _ _)
    (fun _ _ _ ↦ ext fun _ ↦ mul_add _ _ _)
    (fun _ _ _ ↦ ext fun _ ↦ mul_left_comm _ _ _)

/-- Sections of twisting sheaves are multiplied pointwise. -/
@[simp]
theorem mul_apply {m : ℤ} (s : Γ(twistingSheaf 𝒜 m, U)) (t : Γ(twistingSheaf 𝒜 n, U)) (x : U) :
    (mul 𝒜 U m n s t).val x = s.val x * t.val x :=
  (rfl)

/-- The multiplication of sections of twisting sheaves is associative, pointwise in the
localizations. -/
theorem mul_assoc_apply {l m : ℤ} (s : Γ(twistingSheaf 𝒜 l, U)) (t : Γ(twistingSheaf 𝒜 m, U))
    (u : Γ(twistingSheaf 𝒜 n, U)) (x : U) :
    (mul 𝒜 U (l + m) n (mul 𝒜 U l m s t) u).val x = (mul 𝒜 U l (m + n) s (mul 𝒜 U m n t u)).val x :=
  mul_assoc _ _ _

/-- The multiplication of sections of twisting sheaves is commutative, pointwise in the
localizations. -/
theorem mul_comm_apply {m : ℤ} (s : Γ(twistingSheaf 𝒜 m, U)) (t : Γ(twistingSheaf 𝒜 n, U))
    (x : U) : (mul 𝒜 U m n s t).val x = (mul 𝒜 U n m t s).val x :=
  mul_comm _ _

/-- The multiplication of sections of twisting sheaves commutes with restriction. -/
@[simp]
theorem res_mul {m : ℤ} (i : V ⟶ U) (s : Γ(twistingSheaf 𝒜 m, U))
    (t : Γ(twistingSheaf 𝒜 n, U)) :
    (twistingSheaf 𝒜 (m + n)).presheaf.map i.op (mul 𝒜 U m n s t) =
      mul 𝒜 V m n ((twistingSheaf 𝒜 m).presheaf.map i.op s)
        ((twistingSheaf 𝒜 n).presheaf.map i.op t) :=
  (rfl)

/-- The product of the sections `r / s` and `r' / s'` is the section `(r * r') / (s * s')`. -/
@[simp]
theorem mul_const {m : ℤ} {i j i' j' : ℕ} (h : (j : ℤ) = i + m) (h' : (j' : ℤ) = i' + n)
    (r s r' s' : A) (hr : r ∈ 𝒜 j) (hs : s ∈ 𝒜 i) (hr' : r' ∈ 𝒜 j') (hs' : s' ∈ 𝒜 i')
    (hU : U ≤ basicOpen 𝒜 s) (hU' : U ≤ basicOpen 𝒜 s') :
    mul 𝒜 U m n (const h r s hr hs U hU) (const h' r' s' hr' hs' U hU') =
      const (by push_cast; omega) (r * r') (s * s') (SetLike.mul_mem_graded hr hr')
        (SetLike.mul_mem_graded hs hs') U
        (fun x hx ↦ by simpa [basicOpen_mul] using And.intro (hU hx) (hU' hx)) :=
  ext fun _ ↦ Localization.mk_mul ..

end twistingSheaf

open twistingSheaf

variable {𝒜} {n : ℤ} {U V : (Proj 𝒜).Opens}

variable (𝒜) in
/-- The map `r ↦ r / 1` from the homogeneous elements of degree `j` to the sections of `𝒪(n)`,
for `j = n`. Over `U = ⊤`, these are the components of the graded map
`A → ⨁ₙ Γ(Proj A, 𝒪(n))`. -/
def toTwistingSheaf {j : ℕ} (h : (j : ℤ) = n) (U : (Proj 𝒜).Opens) :
    𝒜 j →+ Γ(twistingSheaf 𝒜 n, U) where
  toFun r := twistingSheaf.const (i := 0)
      (by omega) (r : A) 1 r.property SetLike.GradedOne.one_mem U
    (by simp [basicOpen_one])
  map_zero' := twistingSheaf.ext fun _ ↦ Localization.mk_zero _
  map_add' r r' := twistingSheaf.ext fun _ ↦ (Localization.add_mk_self _ _ _).symm

/-- The section `toTwistingSheaf 𝒜 h U r` is the section `r / 1`. -/
theorem toTwistingSheaf_eq_const {j : ℕ} (h : (j : ℤ) = n) (U : (Proj 𝒜).Opens) (r : 𝒜 j) :
    toTwistingSheaf 𝒜 h U r = twistingSheaf.const (i := 0) (by omega) (r : A) 1 r.property
      SetLike.GradedOne.one_mem U (by simp [basicOpen_one]) :=
  (rfl)

/-- The value of `toTwistingSheaf 𝒜 h U r` at a point is the fraction `r / 1`. -/
@[simp]
theorem toTwistingSheaf_apply_apply {j : ℕ} (h : (j : ℤ) = n) (U : (Proj 𝒜).Opens) (r : 𝒜 j)
    (x : U) : (toTwistingSheaf 𝒜 h U r).val x = Localization.mk (r : A) 1 :=
  (rfl)

/-- The sections `r / 1` are compatible with restriction. -/
@[simp]
theorem res_toTwistingSheaf {j : ℕ} (h : (j : ℤ) = n) (i : V ⟶ U) (r : 𝒜 j) :
    (twistingSheaf 𝒜 n).presheaf.map i.op (toTwistingSheaf 𝒜 h U r) =
      toTwistingSheaf 𝒜 h V r :=
  (rfl)

/-- The sections `r / 1` are multiplicative: the product of `r / 1` and `r' / 1` is
`(r * r') / 1`. -/
@[simp]
theorem mul_toTwistingSheaf {m : ℤ} {i j : ℕ} (hi : (i : ℤ) = m) (hj : (j : ℤ) = n)
    (U : (Proj 𝒜).Opens) (r : 𝒜 i) (r' : 𝒜 j) :
    mul 𝒜 U m n (toTwistingSheaf 𝒜 hi U r) (toTwistingSheaf 𝒜 hj U r') =
      toTwistingSheaf 𝒜
          (by push_cast; omega) U ⟨r * r', SetLike.mul_mem_graded r.property r'.property⟩ :=
  twistingSheaf.ext fun _ ↦ (Localization.mk_mul ..).trans (congrArg _ (Subtype.ext (mul_one 1)))

/-- Scalar multiplication by the pullback of `c : R` along `Proj.toSpecCoeff 𝒜` on
`toTwistingSheaf` agrees with `toTwistingSheaf` of `c • r`. -/
theorem toSpecCoeff_appTop_smul_toTwistingSheaf {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {n : ℤ} {j : ℕ} (h : (j : ℤ) = n)
    (c : R) (r : 𝒜 j) :
    ((toSpecCoeff 𝒜).appTop ((Scheme.ΓSpecIso (.of R)).inv c)) • toTwistingSheaf 𝒜 h ⊤ r =
      toTwistingSheaf 𝒜 h ⊤ (c • r) := by
  refine twistingSheaf.ext fun x ↦ ?_
  rw [twistingSheaf.smul_apply, toTwistingSheaf_apply_apply, toTwistingSheaf_apply_apply,
    val_toSpecCoeff_appTop_apply, Localization.mk_mul, one_mul, Submodule.coe_smul,
    Algebra.smul_def]

/-- On `D₊(f)`, multiplying the section `fᵏ / 1` of `𝒪(n)` by the function `g / fᵏ` gives the
section `g / 1`, for `f` homogeneous of degree `d` and for `fᵏ` and `g` of degree `j = n`. -/
theorem awayToSection_mk_smul_toTwistingSheaf_pow {j d : ℕ} (h : (j : ℤ) = n) {f : A}
    (hf : f ∈ 𝒜 d) (k : ℕ) (hfk : f ^ k ∈ 𝒜 j) (g : 𝒜 j) (hg : (g : A) ∈ 𝒜 (k • d)) :
    awayToSection 𝒜 f (HomogeneousLocalization.Away.mk 𝒜 hf k g hg) •
        toTwistingSheaf 𝒜 h (basicOpen 𝒜 f) ⟨f ^ k, hfk⟩ =
      toTwistingSheaf 𝒜 h (basicOpen 𝒜 f) g := by
  refine twistingSheaf.ext fun x ↦ ?_
  rw [twistingSheaf.smul_apply, val_awayToSection_mk_apply, toTwistingSheaf_apply_apply,
    toTwistingSheaf_apply_apply, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp [mul_comm]⟩

/-- On `D₊(f)`, multiplying the section `f / 1` of `𝒪(n)` by the function `g / f` gives the
section `g / 1`, for `f` and `g` of degree `j = n`. -/
theorem awayToSection_mk_smul_toTwistingSheaf {j : ℕ} (h : (j : ℤ) = n) (f g : 𝒜 j) :
    awayToSection 𝒜 (f : A) (HomogeneousLocalization.Away.mk 𝒜 f.property 1 g (by simp)) •
        toTwistingSheaf 𝒜 h (basicOpen 𝒜 (f : A)) f =
      toTwistingSheaf 𝒜 h (basicOpen 𝒜 (f : A)) g := by
  simpa only [pow_one] using
    awayToSection_mk_smul_toTwistingSheaf_pow h f.property 1 (by simp) g (by simp)

variable (𝒜) in
/-- Over every open `U`, the sections of the structure sheaf of `Proj` are the sections of
`𝒪(0)`: the inclusions `A_{(x)} → A_x` identify the local fractions of degree `0` in the
homogeneous localizations with those in the localizations. -/
def sectionsLinearEquivTwistingSheafZero (U : (Proj 𝒜).Opens) :
    Γ(Proj 𝒜, U) ≃ₗ[Γ(Proj 𝒜, U)] Γ(twistingSheaf 𝒜 0, U) where
  toFun a := ⟨fun x ↦ (a.val x).val, isLocallyFraction_val a⟩
  map_add' a b := twistingSheaf.ext fun x ↦ HomogeneousLocalization.val_add _ _
  map_smul' a b := twistingSheaf.ext fun x ↦ HomogeneousLocalization.val_mul _ _
  invFun f := ⟨fun x ↦ (exists_val_eq f.property x).choose, fun x ↦ by
    obtain ⟨V, m, iVU, i, j, h, r, s, hs, w⟩ := f.property x
    obtain rfl : j = i := by omega
    refine ⟨V, m, iVU, j, r, s, hs, fun y ↦ HomogeneousLocalization.val_injective _ ?_⟩
    rw [HomogeneousLocalization.val_mk]
    exact (exists_val_eq f.property (iVU y)).choose_spec.trans (w y)⟩
  left_inv a := Subtype.ext <| funext fun x ↦ HomogeneousLocalization.val_injective _
    (exists_val_eq (isLocallyFraction_val a) x).choose_spec
  right_inv f := twistingSheaf.ext fun x ↦ (exists_val_eq f.property x).choose_spec

/-- The comparison of the structure sheaf with `𝒪(0)` preserves the value in each
localization. -/
@[simp]
theorem sectionsLinearEquivTwistingSheafZero_apply_apply (U : (Proj 𝒜).Opens) (a : Γ(Proj 𝒜, U))
    (x : U) : (sectionsLinearEquivTwistingSheafZero 𝒜 U a).val x = (a.val x).val :=
  (rfl)

/-- The comparison of the structure sheaf with `𝒪(0)` commutes with restriction of sections. -/
theorem sectionsLinearEquivTwistingSheafZero_res (i : V ⟶ U) (a : Γ(Proj 𝒜, U)) :
    sectionsLinearEquivTwistingSheafZero 𝒜 V ((Proj 𝒜).presheaf.map i.op a) =
      (twistingSheaf 𝒜 0).presheaf.map i.op (sectionsLinearEquivTwistingSheafZero 𝒜 U a) :=
  (rfl)

/-- The inverse of the degree-zero comparison preserves the value in each localization. -/
@[simp]
theorem sectionsLinearEquivTwistingSheafZero_symm_apply_val (U : (Proj 𝒜).Opens)
    (s : Γ(twistingSheaf 𝒜 0, U)) (x : U) :
    (((sectionsLinearEquivTwistingSheafZero 𝒜 U).symm s).val x).val = s.val x :=
  congrArg (fun t : Γ(twistingSheaf 𝒜 0, U) ↦ t.val x)
    ((sectionsLinearEquivTwistingSheafZero 𝒜 U).apply_symm_apply s)

/-- Multiplying by the section of `𝒪(0)` corresponding to a section `a` of the structure sheaf
is the scalar multiplication by `a`, pointwise in the localizations. -/
theorem mul_sectionsLinearEquivTwistingSheafZero_apply (a : Γ(Proj 𝒜, U))
    (t : Γ(twistingSheaf 𝒜 n, U)) (x : U) :
    (mul 𝒜 U 0 n (sectionsLinearEquivTwistingSheafZero 𝒜 U a) t).val x = (a • t).val x :=
  (rfl)

variable (𝒜) in
/-- **The twisting sheaf `𝒪(0)` is the structure sheaf of `Proj`.** -/
def unitIsoTwistingSheafZero : SheafOfModules.unit (Proj 𝒜).ringCatSheaf ≅ twistingSheaf 𝒜 0 :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso <| PresheafOfModules.isoMk
    (fun U ↦ (sectionsLinearEquivTwistingSheafZero 𝒜 U.unop).toModuleIso) fun _ _ _ ↦ rfl

/-- The forward map of `unitIsoTwistingSheafZero` on sections over `U` is
`sectionsLinearEquivTwistingSheafZero`. -/
@[simp]
theorem unitIsoTwistingSheafZero_hom_app_apply (U : (Proj 𝒜).Opens) (a : Γ(Proj 𝒜, U)) :
    Scheme.Modules.Hom.app (unitIsoTwistingSheafZero 𝒜).hom U a =
      sectionsLinearEquivTwistingSheafZero 𝒜 U a :=
  (rfl)

/-- The backward map of `unitIsoTwistingSheafZero` on sections over `U` is the inverse of
`sectionsLinearEquivTwistingSheafZero`. -/
@[simp]
theorem unitIsoTwistingSheafZero_inv_app_apply (U : (Proj 𝒜).Opens)
    (f : Γ(twistingSheaf 𝒜 0, U)) :
    Scheme.Modules.Hom.app (unitIsoTwistingSheafZero 𝒜).inv U f =
      (sectionsLinearEquivTwistingSheafZero 𝒜 U).symm f :=
  (rfl)

end Proj

end AlgebraicGeometry
