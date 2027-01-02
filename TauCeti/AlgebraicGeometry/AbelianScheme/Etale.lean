/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.MulBy
public import TauCeti.AlgebraicGeometry.AbelianScheme.Rigidity.Homomorphism
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Etale
import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
import TauCeti.AlgebraicGeometry.Fibers.MorphismProperties
import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility

/-!
# Étale multiplication and étale torsion on abelian schemes

For an abelian scheme `A` over an arbitrary base `S` and an integer `n`, multiplication by `n` is
étale exactly when, at every point `s` of `S`, either `n` is nonzero in the residue field `κ(s)` or
the fibre `A_s` has dimension zero. In particular `[n]` is étale when `n` is invertible on `S`,
and, after base change to the open subscheme of `S` where `n` is invertible, `[n]` is étale
there. The pointwise condition is also necessary for `[n]` to be étale
(`etale_mulBy_left_iff`).

Under the same hypothesis the scheme-theoretic `n`-torsion `A[n]`, the fibre product of `[n]` with
the zero section, is finite and étale over `S`, being the base change of `[n]` along the zero
section. Being finite and flat needs much less. In every residue characteristic, `A[n]` is flat over
`S` for every integer `n`, and it is finite for every nonzero `n`, or for every `n` when all fibres
have dimension zero. Its rank over a point where the fibre has dimension `g` is then `|n| ^ (2g)`.

The proof reduces to the fibres: under the same pointwise condition `[n]` is finite and flat, so
étaleness is detected on the fibres, and there `[n]` is multiplication by `n` on an abelian variety
over `κ(s)`, which is étale exactly when `n` is nonzero in `κ(s)` or the abelian variety has
dimension zero.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.etale_mulBy_left`: if at every point `s` of the base
  either `n ≠ 0` in `κ(s)` or the fibre `A_s` has dimension zero, then `[n]` is étale.
* `TauCeti.AlgebraicGeometry.AbelianScheme.etale_mulBy_left_iff`: this sufficient condition is
  also necessary.
* `TauCeti.AlgebraicGeometry.AbelianScheme.etale_mulBy_left_of_isUnit`: `[n]` is étale when `n`
  is invertible on the base.
* `TauCeti.AlgebraicGeometry.AbelianScheme.etale_baseChange_basicOpen_mulBy_left`: `[n]` is étale
  over the open subscheme of the base where `n` is invertible.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isFinite_pullback_snd_mulBy_left_zeroSection` and
  `TauCeti.AlgebraicGeometry.AbelianScheme.etale_pullback_snd_mulBy_left_zeroSection`: the
  `n`-torsion `A[n]` is then finite étale over the base.
* `TauCeti.AlgebraicGeometry.AbelianScheme.flat_pullback_snd_mulBy_left_zeroSection`: for every `n`,
  the `n`-torsion `A[n]` is flat over the base.
* `TauCeti.AlgebraicGeometry.AbelianScheme.finrank_pullback_snd_mulBy_left_zeroSection`: for
  `n ≠ 0`, the `n`-torsion `A[n]` has rank `|n| ^ (2g)`, for `g` the relative dimension.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isPullback_torsion`: the torsion
  subgroup scheme `A[n]`, a group scheme over `S`, is the fibre product of `[n]` with the zero
  section. It is finite for `n ≠ 0`, flat for every `n`, and of rank `|n| ^ (2g)` for `n ≠ 0`
  (`TauCeti.AlgebraicGeometry.AbelianScheme.isFinite_torsion_hom`,
  `TauCeti.AlgebraicGeometry.AbelianScheme.flat_torsion_hom`,
  `TauCeti.AlgebraicGeometry.AbelianScheme.finrank_torsion_hom`).

## References

* J. S. Milne, *Abelian Varieties* (2008), Chapter I, Theorem 7.2 and Remark 7.3.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter I, §1.
* The Stacks Project, Tag 02G8 (unramifiedness is detected on the fibres).
-/

public section

open AlgebraicGeometry CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.AbelianScheme

universe u

variable {S : Scheme.{u}} (A : AbelianScheme S) {n : ℤ}

/-- On the fibre of `A` over a point `s` where `n` is nonzero in `κ(s)` or the fibre has dimension
zero, multiplication by `n` is étale. -/
private lemma etale_baseChange_fromSpecResidueField_mulBy_left (s : S)
    (hn : (n : S.residueField s) ≠ 0 ∨ A.relativeDimension s = 0) :
    Etale ((A.baseChange (S.fromSpecResidueField s)).mulBy n).left := by
  rcases hn with h | h
  · -- Over the field `κ(s)` this is multiplication by `n` on an abelian variety.
    rw [← toOverHom_mulBy_toAbelianVariety]
    exact AbelianVariety.etale_mulBy_of_intCast_ne_zero
      ((A.baseChange (S.fromSpecResidueField s)).toAbelianVariety (K := S.residueField s)) h
  · -- The fibre over `s` has relative dimension zero, where `[n]` is the identity.
    rw [mulBy_eq_id_of_relativeDimension_eq_zero _ fun t ↦
      (A.relativeDimension_baseChange_fromSpecResidueField s t).trans h, Over.id_left]
    infer_instance

variable {A} in
/-- **Multiplication by `n` is étale when no positive-dimensional fibre has residue characteristic
dividing `n`.** If at
every point `s` of `S` either `n` is nonzero in the residue field `κ(s)` or the fibre of `A` over
`s` has dimension zero, then `[n]` is étale. -/
theorem etale_mulBy_left
    (hn : ∀ s : S, (n : S.residueField s) ≠ 0 ∨ A.relativeDimension s = 0) :
    Etale (A.mulBy n).left := by
  have := flat_mulBy_left (A := A) (n := n) <| (eq_or_ne n 0).symm.imp_right fun h s ↦
    (hn s).resolve_left (by rw [h, Int.cast_zero]; exact not_not.mpr rfl)
  refine (A.mulBy n).etale_left_iff_forall_pullback_fromSpecResidueField.mpr fun s ↦ ?_
  rw [pullback_map_mulBy]
  exact A.etale_baseChange_fromSpecResidueField_mulBy_left s (hn s)

/-- **The étale locus of multiplication by `n`.** Multiplication by `n` on an abelian scheme is
étale if and only if, at every point `s` of the base, either `n` is nonzero in the residue field
`κ(s)` or the fibre of `A` over `s` has dimension zero. -/
theorem etale_mulBy_left_iff :
    Etale (A.mulBy n).left ↔ ∀ s : S, (n : S.residueField s) ≠ 0 ∨ A.relativeDimension s = 0 := by
  refine ⟨fun h s ↦ ?_, etale_mulBy_left⟩
  -- The fibre of `[n]` over `s` is multiplication by `n` on an abelian variety over `κ(s)`.
  let B := (A.baseChange (S.fromSpecResidueField s)).toAbelianVariety (K := S.residueField s)
  have hB : Etale (AbelianVariety.Hom.toSchemeHom (AbelianVariety.mulBy B n)) := by
    have := MorphismProperty.overPullbackMap (S.fromSpecResidueField s) (A.mulBy n) h
    rwa [pullback_map_mulBy, ← toOverHom_mulBy_toAbelianVariety] at this
  by_cases hd : B.dim = 0
  · right
    exact (A.relativeDimension_baseChange_fromSpecResidueField s _).symm.trans
      ((dim_toAbelianVariety_eq_zero_iff _ (IsLocalRing.closedPoint (S.residueField s))).mp hd)
  · exact Or.inl ((AbelianVariety.etale_mulBy_iff B
      ((AbelianVariety.dim_nonneg B).lt_of_ne' hd) n).mp hB)

/-- **Multiplication by an integer invertible on the base is étale.** -/
theorem etale_mulBy_left_of_isUnit (hn : IsUnit (n : Γ(S, ⊤))) : Etale (A.mulBy n).left :=
  etale_mulBy_left fun s ↦ Or.inl <| by
    rw [← map_intCast (S.evaluation ⊤ s trivial).hom]
    exact (hn.map (S.evaluation ⊤ s trivial).hom).ne_zero

/-- **Multiplication by `n` is étale over the locus where `n` is invertible.** After base change to
the open subscheme of `S` where `n` is invertible, multiplication by `n` is étale. -/
theorem etale_baseChange_basicOpen_mulBy_left :
    Etale ((A.baseChange (S.basicOpen (n : Γ(S, ⊤))).ι).mulBy n).left :=
  etale_mulBy_left fun t ↦ Or.inl (Scheme.intCast_residueField_basicOpen_intCast_ne_zero t)

/-! ### The `n`-torsion -/

/-- **`A[n]` is the fibre of `[n]` over the zero section.** On underlying schemes, the square formed
by the inclusion `A[n] ⟶ A` of the torsion subgroup scheme, the structure morphism of `A[n]`,
multiplication by `n` and the zero section is a pullback square. -/
theorem isPullback_torsion (n : ℤ) :
    IsPullback (GroupScheme.torsionι (CommGrp.mk A.toOver) n).left
      (GroupScheme.torsion (CommGrp.mk A.toOver) n).X.hom (A.mulBy n).left A.zeroSection := by
  simpa [← mulBy_eq_zpow] using
    (GroupScheme.isPullback_torsionι (CommGrp.mk A.toOver) n).map (Over.forget S)

variable {A} in
/-- **The `n`-torsion is finite for `n ≠ 0`**, in every residue characteristic. If `n ≠ 0` or
every fibre of `A` has dimension zero, then the scheme-theoretic `n`-torsion `A[n]`, the fibre
product of `[n]` with the zero section, is finite over `S`. -/
theorem isFinite_pullback_snd_mulBy_left_zeroSection
    (hn : n ≠ 0 ∨ ∀ s, A.relativeDimension s = 0) :
    IsFinite (pullback.snd (A.mulBy n).left A.zeroSection) :=
  have := isFinite_mulBy_left hn
  inferInstance

/-- **The `n`-torsion of an abelian scheme is flat.** For every integer `n`, the scheme-theoretic
`n`-torsion `A[n]`, the fibre product of `[n]` with the zero section, is flat over the base, in
every residue characteristic. For `n = 0` it is `A` itself. -/
instance flat_pullback_snd_mulBy_left_zeroSection (n : ℤ) :
    Flat (pullback.snd (A.mulBy n).left A.zeroSection) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h : (A.mulBy 0).left = A.toOver.hom ≫ A.zeroSection := by
      rw [mulBy_zero, Hom.one_def, Over.comp_left, Over.toUnit_left]
    have h' : pullback.snd (A.toOver.hom ≫ A.zeroSection) A.zeroSection =
        pullback.fst _ _ ≫ A.toOver.hom := by
      rw [← cancel_mono A.zeroSection, ← pullback.condition, Category.assoc]
    rw [h, h']
    infer_instance
  · have := flat_mulBy_left (A := A) (.inl hn)
    infer_instance

variable {A} in
/-- **The torsion subgroup scheme `A[n]` is finite for `n ≠ 0`**, in every residue characteristic.
More generally it is finite if `n ≠ 0` or every fibre of `A` has dimension zero. -/
theorem isFinite_torsion_hom (hn : n ≠ 0 ∨ ∀ s, A.relativeDimension s = 0) :
    IsFinite (GroupScheme.torsion (CommGrp.mk A.toOver) n).X.hom :=
  MorphismProperty.of_isPullback (A.isPullback_torsion n) (isFinite_mulBy_left hn)

instance isFinite_torsion_hom_of_neZero (n : ℤ) [NeZero n] :
    IsFinite (GroupScheme.torsion (CommGrp.mk A.toOver) n).X.hom :=
  isFinite_torsion_hom (.inl (NeZero.ne n))

/-- **The torsion subgroup scheme `A[n]` is flat for every integer `n`**, in every residue
characteristic. -/
instance flat_torsion_hom (n : ℤ) :
    Flat (GroupScheme.torsion (CommGrp.mk A.toOver) n).X.hom := by
  rw [← (A.isPullback_torsion n).isoPullback_hom_snd]
  infer_instance

variable {A} in
/-- **The rank of the `n`-torsion.** For `n ≠ 0`, the scheme-theoretic `n`-torsion `A[n]`, the fibre
product of `[n]` with the zero section, has rank `|n| ^ (2g)` over a point of the base where the
fibre of `A` has dimension `g`, in every residue characteristic. More generally this holds, with
`0⁰ = 1`, if `n ≠ 0` or every fibre of `A` has dimension zero. -/
@[simp]
theorem finrank_pullback_snd_mulBy_left_zeroSection
    (hn : n ≠ 0 ∨ ∀ s, A.relativeDimension s = 0) (s : S) :
    (pullback.snd (A.mulBy n).left A.zeroSection).finrank s =
      n.natAbs ^ (2 * A.relativeDimension s) := by
  have := isFinite_mulBy_left hn
  have := flat_mulBy_left hn
  rw [Scheme.Hom.finrank_pullback_snd, finrank_mulBy_left hn, ← Scheme.Hom.comp_apply,
    zeroSection_comp_toOver_hom]
  simp

variable {A} in
/-- **The rank of the torsion subgroup scheme `A[n]`** is `|n| ^ (2g)` over a point of the base
where the fibre of `A` has dimension `g`, if `n ≠ 0` or every fibre of `A` has dimension zero. -/
@[simp]
theorem finrank_torsion_hom (hn : n ≠ 0 ∨ ∀ s, A.relativeDimension s = 0) (s : S) :
    (GroupScheme.torsion (CommGrp.mk A.toOver) n).X.hom.finrank s =
      n.natAbs ^ (2 * A.relativeDimension s) := by
  have := isFinite_pullback_snd_mulBy_left_zeroSection hn
  rw [← (A.isPullback_torsion n).isoPullback_hom_snd, Scheme.Hom.finrank_comp_left_of_isIso,
    finrank_pullback_snd_mulBy_left_zeroSection hn]

variable {A} in
/-- **The `n`-torsion is étale when no positive-dimensional fibre has residue characteristic
dividing `n`.** If at every
point `s` of `S` either `n` is nonzero in `κ(s)` or the fibre of `A` over `s` has dimension zero,
then the scheme-theoretic `n`-torsion `A[n]`, the fibre product of `[n]` with the zero section,
is étale over `S`. -/
theorem etale_pullback_snd_mulBy_left_zeroSection
    (hn : ∀ s : S, (n : S.residueField s) ≠ 0 ∨ A.relativeDimension s = 0) :
    Etale (pullback.snd (A.mulBy n).left A.zeroSection) :=
  have := etale_mulBy_left hn
  inferInstance

end TauCeti.AlgebraicGeometry.AbelianScheme
