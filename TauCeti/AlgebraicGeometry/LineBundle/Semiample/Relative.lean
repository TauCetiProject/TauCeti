/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Relative
public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Basic

/-!
# Relatively semiample line-bundle classes

Let `f : X ⟶ S` be a morphism of schemes. A line-bundle class `a` on `X` is *relatively
semiample* for `f`, or `f`-semiample, if some positive power `aⁿ` is relatively globally generated
for `f` (`LineBundleClass.IsRelativelyGloballyGenerated`): over every affine open `V` of `S`, the
restriction of `aⁿ` to `f⁻¹ V` is globally generated, with one exponent `n` for all `V`. This is the
relative form of semiampleness (`LineBundleClass.IsSemiample`), to which it reduces over an affine
base, in particular over the spectrum of a field. A relatively semiample class defines, through a
relatively globally generated power, a morphism from `X` to a projective bundle over `S`, the
starting point of the relative contraction attached to it.

As in the absolute case, the exponent can be replaced by any positive multiple of it, relatively
semiample classes form a submonoid of the Picard group, and a class is relatively semiample exactly
when one of its positive powers is. Semiample classes are relatively semiample for every morphism.
If a positive power of `a` is the pullback `f^* b` of a class on the base, then `a` is relatively
semiample, since `b` is globally generated on every affine open of `S`; in particular every class
pulled back from the base is. Relative semiampleness is preserved by pullback along every morphism
`g : X' ⟶ X`, for the composite `g ≫ f`, and it restricts to open subschemes of the base.

**Relatively semiample classes are relatively nef.** The scheme-theoretic fibre `X_s` over a point
`s` of `S` maps into `f⁻¹ V` for every affine open `V` containing `s`, so the restriction of a
relatively globally generated power `aⁿ` to `X_s` is globally generated, hence nef over the residue
field `κ(s)` (`LineBundleClass.IsGloballyGenerated.isNef`). Thus `a` is nef on every fibre, closed
or not, which is relative nefness `LineBundleClass.IsRelNef`. No hypothesis on `f` or on `S` is
needed.

## Main declarations

* `LineBundleClass.IsRelativelySemiample f a`: some positive power of `a` is relatively globally
  generated for `f`.
* `LineBundleClass.relativelySemiampleClasses f`: the submonoid of relatively semiample classes.
* `LineBundleClass.isRelativelySemiample_iff_isSemiample`: over an affine base, relative
  semiampleness is semiampleness.
* `LineBundleClass.isRelativelySemiample_of_pow_eq_pullback`: if `aⁿ = f^* b` for some `n > 0`,
  then `a` is relatively semiample.
* `LineBundleClass.IsRelativelySemiample.pullback`: relative semiampleness is preserved by pullback.
* `LineBundleClass.IsRelativelySemiample.isSemiample_pullback_fiberι`: a relatively semiample class
  is semiample on every fibre.
* `LineBundleClass.IsRelativelySemiample.isRelNef`: relatively semiample classes are relatively
  nef, so `relativelySemiampleClasses f ≤ relNefClasses f`.
* `projectiveLine.isRelativelySemiample_picardDegreeEquiv_symm_iff`: `𝒪(n)` on `ℙ¹_k` is
  relatively semiample over `Spec k` exactly when `n ≥ 0`.

## References

* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Ergebnisse der Mathematik 48, Springer,
  2004, Definition 2.1.26 and Example 1.4.5.
* S. Schröer, *There is no Enriques surface over the integers*, Annals of Mathematics 197 (2023),
  proof of Theorem 1.3, for relatively semiample sheaves and the contractions they define.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {X Y S : Scheme.{u}}

/-- A line-bundle class `a` on `X` is **relatively semiample** for a morphism `f : X ⟶ S`, or
`f`-semiample, if some positive power `aⁿ`, `n > 0`, is relatively globally generated for `f`. -/
def IsRelativelySemiample (f : X ⟶ S) (a : LineBundleClass X) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (a ^ n).IsRelativelyGloballyGenerated f

/-- Relative semiampleness unfolded: some positive power is relatively globally generated. -/
theorem isRelativelySemiample_iff {f : X ⟶ S} {a : LineBundleClass X} :
    a.IsRelativelySemiample f ↔ ∃ n : ℕ, 0 < n ∧ (a ^ n).IsRelativelyGloballyGenerated f :=
  Iff.rfl

/-- A relatively globally generated class is relatively semiample, with exponent one. -/
theorem IsRelativelyGloballyGenerated.isRelativelySemiample {f : X ⟶ S} {a : LineBundleClass X}
    (h : a.IsRelativelyGloballyGenerated f) : a.IsRelativelySemiample f :=
  ⟨1, Nat.one_pos, by rwa [pow_one]⟩

/-- A semiample class is relatively semiample for every morphism. -/
theorem IsSemiample.isRelativelySemiample {a : LineBundleClass X} (h : a.IsSemiample)
    (f : X ⟶ S) : a.IsRelativelySemiample f := by
  obtain ⟨n, hn, hgen⟩ := isSemiample_iff.mp h
  exact ⟨n, hn, hgen.isRelativelyGloballyGenerated f⟩

/-- The trivial class is relatively semiample. -/
@[simp]
theorem isRelativelySemiample_one (f : X ⟶ S) : (1 : LineBundleClass X).IsRelativelySemiample f :=
  (isRelativelyGloballyGenerated_one f).isRelativelySemiample

section Power

variable {f : X ⟶ S} {a b : LineBundleClass X}

/-- The exponent witnessing relative semiampleness can be replaced by any multiple of it: if `a` is
relatively semiample, then there is `m > 0` with `a^(m * n)` relatively globally generated for
every `n`. -/
theorem IsRelativelySemiample.exists_pos_isRelativelyGloballyGenerated_pow_mul
    (h : a.IsRelativelySemiample f) :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, (a ^ (m * n)).IsRelativelyGloballyGenerated f := by
  obtain ⟨m, hm, hgen⟩ := h
  exact ⟨m, hm, fun n ↦ by simpa only [pow_mul] using hgen.pow n⟩

/-- Every natural power of a relatively semiample class is relatively semiample. -/
theorem IsRelativelySemiample.pow (h : a.IsRelativelySemiample f) (n : ℕ) :
    (a ^ n).IsRelativelySemiample f := by
  obtain ⟨m, hm, hgen⟩ := h.exists_pos_isRelativelyGloballyGenerated_pow_mul
  exact ⟨m, hm, by simpa only [← pow_mul, mul_comm n m] using hgen n⟩

/-- If a positive power of `a` is relatively semiample, then so is `a`. -/
theorem IsRelativelySemiample.of_pow {n : ℕ} (hn : 0 < n) (h : (a ^ n).IsRelativelySemiample f) :
    a.IsRelativelySemiample f := by
  obtain ⟨m, hm, hgen⟩ := h
  exact ⟨n * m, Nat.mul_pos hn hm, by rwa [pow_mul]⟩

/-- A positive power `aⁿ` of a class is relatively semiample exactly when `a` is. -/
@[simp]
theorem isRelativelySemiample_pow_iff {n : ℕ} (hn : 0 < n) :
    (a ^ n).IsRelativelySemiample f ↔ a.IsRelativelySemiample f :=
  ⟨IsRelativelySemiample.of_pow hn, fun h ↦ h.pow n⟩

/-- The product of two relatively semiample classes is relatively semiample. -/
theorem IsRelativelySemiample.mul (ha : a.IsRelativelySemiample f)
    (hb : b.IsRelativelySemiample f) : (a * b).IsRelativelySemiample f := by
  obtain ⟨m, hm, hgm⟩ := ha
  obtain ⟨n, hn, hgn⟩ := hb
  refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [mul_pow, pow_mul, pow_mul']
  exact (hgm.pow n).mul (hgn.pow m)

/-- The **relatively semiample classes** for `f : X ⟶ S`, a submonoid of the Picard group of
`X`. -/
def relativelySemiampleClasses (f : X ⟶ S) : Submonoid (LineBundleClass X) where
  carrier := {a | a.IsRelativelySemiample f}
  one_mem' := isRelativelySemiample_one f
  mul_mem' ha hb := ha.mul hb

/-- Membership in the submonoid of relatively semiample classes is relative semiampleness. -/
@[simp]
theorem mem_relativelySemiampleClasses :
    a ∈ relativelySemiampleClasses f ↔ a.IsRelativelySemiample f :=
  Iff.rfl

end Power

/-- **Over an affine base, relative semiampleness is semiampleness**; in particular over the
spectrum of a field. -/
theorem isRelativelySemiample_iff_isSemiample [IsAffine S] (f : X ⟶ S) (a : LineBundleClass X) :
    a.IsRelativelySemiample f ↔ a.IsSemiample := by
  simp only [isRelativelySemiample_iff, isSemiample_iff,
    isRelativelyGloballyGenerated_iff_isGloballyGenerated]

/-- **A class with a positive power pulled back from the base is relatively semiample.** If
`aⁿ = f^* b` for some `n > 0` and some class `b` on `S`, then `a` is relatively semiample for
`f`. -/
theorem isRelativelySemiample_of_pow_eq_pullback {f : X ⟶ S} {a : LineBundleClass X}
    {b : LineBundleClass S} {n : ℕ} (hn : 0 < n) (h : a ^ n = pullback f b) :
    a.IsRelativelySemiample f :=
  ⟨n, hn, h ▸ isRelativelyGloballyGenerated_pullback f b⟩

/-- Every class pulled back from the base is relatively semiample. -/
theorem isRelativelySemiample_pullback (f : X ⟶ S) (b : LineBundleClass S) :
    (pullback f b).IsRelativelySemiample f :=
  isRelativelySemiample_of_pow_eq_pullback Nat.one_pos (pow_one _)

/-- **Relative semiampleness is preserved by pullback.** If `a` is relatively semiample for
`f : X ⟶ S`, then for every morphism `g : Y ⟶ X` the pullback of `a` is relatively semiample for
`g ≫ f`. -/
theorem IsRelativelySemiample.pullback {f : X ⟶ S} {a : LineBundleClass X}
    (h : a.IsRelativelySemiample f) (g : Y ⟶ X) :
    (LineBundleClass.pullback g a).IsRelativelySemiample (g ≫ f) := by
  obtain ⟨n, hn, hgen⟩ := h
  exact ⟨n, hn, by simpa only [pullback_pow] using hgen.pullback g⟩

/-- **A relatively semiample class is semiample on every fibre.** No hypothesis on the morphism is
needed. -/
theorem IsRelativelySemiample.isSemiample_pullback_fiberι {f : X ⟶ S} {a : LineBundleClass X}
    (h : a.IsRelativelySemiample f) (s : S) :
    (LineBundleClass.pullback (f.fiberι s) a).IsSemiample := by
  obtain ⟨n, hn, hgen⟩ := h
  exact isSemiample_iff.mpr
    ⟨n, hn, by simpa only [pullback_pow] using hgen.isGloballyGenerated_pullback_fiberι s⟩

/-- **Relative semiampleness restricts to open subschemes of the base.** If `a` is relatively
semiample for `f`, then for every open `U` of `S` the restriction of `a` to `f⁻¹ U` is relatively
semiample for `f ∣_ U : f⁻¹ U ⟶ U`. -/
theorem IsRelativelySemiample.morphismRestrict {f : X ⟶ S} {a : LineBundleClass X}
    (h : a.IsRelativelySemiample f) (U : S.Opens) :
    (LineBundleClass.pullback (f ⁻¹ᵁ U).ι a).IsRelativelySemiample (f ∣_ U) := by
  obtain ⟨n, hn, hgen⟩ := h
  exact ⟨n, hn, by simpa only [pullback_pow] using hgen.morphismRestrict U⟩

/-- **Relatively semiample classes are relatively nef.** If `a` is relatively semiample for `f`,
then for every point `s` of `S`, closed or not, the pullback of `a` to the scheme-theoretic fibre
`X_s` is nef over `κ(s)`. No hypothesis on `f` or on `S` is needed. -/
theorem IsRelativelySemiample.isRelNef {f : X ⟶ S} {a : LineBundleClass X}
    (h : a.IsRelativelySemiample f) : IsRelNef f a :=
  (isRelNef_iff f a).mpr fun s ↦ (h.isSemiample_pullback_fiberι s).isNef _ _

/-- The relatively semiample classes are contained in the relatively nef classes. -/
theorem relativelySemiampleClasses_le_relNefClasses (f : X ⟶ S) :
    relativelySemiampleClasses f ≤ relNefClasses f :=
  fun _ ha ↦ mem_relNefClasses.mpr (IsRelativelySemiample.isRelNef ha)

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (k : Type u) [Field k]

/-- **Relative semiampleness on the projective line.** Over `Spec k`, the class of the twisting
sheaf `𝒪(n)` on `ℙ¹_k`, which is `(picardDegreeEquiv k).symm n`, is relatively semiample exactly
when `n ≥ 0`. -/
theorem isRelativelySemiample_picardDegreeEquiv_symm_iff (n : ℤ) :
    ((picardDegreeEquiv k).symm n).toMul.IsRelativelySemiample
      (projectiveLine k ↘ Spec (.of k)) ↔ 0 ≤ n := by
  rw [LineBundleClass.isRelativelySemiample_iff_isSemiample,
    isSemiample_picardDegreeEquiv_symm_iff]

end TauCeti.AlgebraicGeometry.projectiveLine
