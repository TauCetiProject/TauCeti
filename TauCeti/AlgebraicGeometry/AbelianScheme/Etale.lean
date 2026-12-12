/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.MulBy
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Etale
import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
import TauCeti.AlgebraicGeometry.Fibers.MorphismProperties

/-!
# Étale multiplication and étale torsion on abelian schemes

For an abelian scheme `A` over an arbitrary base `S` and an integer `n`, multiplication by `n` is
étale exactly when, at every point `s` of `S`, either `n` is nonzero in the residue field `κ(s)` or
the fibre `A_s` has dimension zero. In particular `[n]` is étale when `n` is invertible on `S`,
and, after base change to the open subscheme of `S` where `n` is invertible, `[n]` is étale
there. On positive-dimensional fibres over points of residue characteristic dividing `n`, `[n]` is
not étale, so this locus is optimal.

Under the same hypothesis the scheme-theoretic `n`-torsion `A[n]`, the fibre product of `[n]` with
the zero section, is finite and étale over `S`, being the base change of `[n]` along the zero
section.

The proof reduces to the fibres: `[n]` is flat and locally of finite presentation (it is finite
and flat away from the residue characteristics dividing `n`), so étaleness is detected on the
fibres, and there `[n]` is multiplication by `n` on an abelian variety over `κ(s)`, which is étale
exactly when `n` is nonzero in `κ(s)` or the abelian variety has dimension zero.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.etale_mulBy_left`: `[n]` is étale away from the
  residue characteristics dividing `n` on positive-dimensional fibres.
* `TauCeti.AlgebraicGeometry.AbelianScheme.etale_mulBy_left_iff`: this sufficient condition is
  also necessary.
* `TauCeti.AlgebraicGeometry.AbelianScheme.etale_mulBy_left_of_isUnit`: `[n]` is étale when `n`
  is invertible on the base.
* `TauCeti.AlgebraicGeometry.AbelianScheme.etale_baseChange_basicOpen_mulBy_left`: `[n]` is étale
  over the open subscheme of the base where `n` is invertible.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isFinite_pullback_snd_mulBy_left_zeroSection` and
  `TauCeti.AlgebraicGeometry.AbelianScheme.etale_pullback_snd_mulBy_left_zeroSection`: the
  `n`-torsion `A[n]` is then finite étale over the base.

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
    rw [mulBy_eq_id_of_relativeDimension_eq_zero _ fun t ↦ by
      rw [relativeDimension_baseChange, S.fromSpecResidueField_apply, h], Over.id_left]
    infer_instance

variable {A} in
/-- **Multiplication by `n` is étale away from the residue characteristics dividing `n`.** If at
every point `s` of `S` either `n` is nonzero in the residue field `κ(s)` or the fibre of `A` over
`s` has dimension zero, then `[n]` is étale. -/
theorem etale_mulBy_left
    (hn : ∀ s : S, (n : S.residueField s) ≠ 0 ∨ A.relativeDimension s = 0) :
    Etale (A.mulBy n).left := by
  have := flat_mulBy_left hn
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
    -- `relativeDimension_baseChange` is stated over `Spec (.of κ(s))`, which is `Spec κ(s)` only up
    -- to definitional unfolding, so the two relative dimensions are compared by `Eq.trans`.
    have h₀ :=
      (dim_toAbelianVariety_eq_zero_iff _ (IsLocalRing.closedPoint (S.residueField s))).mp hd
    have h₁ := A.relativeDimension_baseChange (S.fromSpecResidueField s)
      (IsLocalRing.closedPoint (S.residueField s))
    exact (congrArg A.relativeDimension (S.fromSpecResidueField_apply s _)).symm.trans
      (h₁.symm.trans h₀)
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
  etale_mulBy_left fun t ↦ Or.inl <| by
    -- `n` is nonzero in `κ(ι t)` because `ι t` lies in the basic open, and the residue field map
    -- `κ(ι t) → κ(t)` is a homomorphism of fields.
    have h : (n : S.residueField ((S.basicOpen (n : Γ(S, ⊤))).ι t)) ≠ 0 := by
      rw [← map_intCast (S.evaluation ⊤ _ trivial).hom]
      exact (S.evaluation_ne_zero_iff_mem_basicOpen _ trivial _).mpr t.property
    rw [← map_intCast ((S.basicOpen (n : Γ(S, ⊤))).ι.residueFieldMap t).hom]
    exact (map_ne_zero _).mpr h

/-! ### The `n`-torsion -/

variable {A} in
/-- **The `n`-torsion is finite away from the residue characteristics dividing `n`.** If at every
point `s` of `S` either `n` is nonzero in `κ(s)` or the fibre of `A` over `s` has dimension zero,
then the scheme-theoretic `n`-torsion `A[n]`, the fibre product of `[n]` with the zero section,
is finite over `S`. -/
theorem isFinite_pullback_snd_mulBy_left_zeroSection
    (hn : ∀ s : S, (n : S.residueField s) ≠ 0 ∨ A.relativeDimension s = 0) :
    IsFinite (pullback.snd (A.mulBy n).left A.zeroSection) :=
  have := isFinite_mulBy_left hn
  inferInstance

variable {A} in
/-- **The `n`-torsion is étale away from the residue characteristics dividing `n`.** If at every
point `s` of `S` either `n` is nonzero in `κ(s)` or the fibre of `A` over `s` has dimension zero,
then the scheme-theoretic `n`-torsion `A[n]`, the fibre product of `[n]` with the zero section,
is étale over `S`. -/
theorem etale_pullback_snd_mulBy_left_zeroSection
    (hn : ∀ s : S, (n : S.residueField s) ≠ 0 ∨ A.relativeDimension s = 0) :
    Etale (pullback.snd (A.mulBy n).left A.zeroSection) :=
  have := etale_mulBy_left hn
  inferInstance

end TauCeti.AlgebraicGeometry.AbelianScheme
