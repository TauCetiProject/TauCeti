/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.SplitHecke.Edge.Injective
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.EdgeHecke

/-!
# Edge coordinates of a split Hecke operator

Let `V` be a hermitian space with an adelic frame, `w` a split place, `J` a level containing
`K_w` and integral at `w`, and `c` a family of representatives of the classes
`Γ_{V,f} \ G_f / J`, integral at `w`, such that the rational points act freely on `G_f / J`. Fix a
uniformizer `π` at `w`, `η_j = diag(π 1_j, 1_{n-j})`, and integral representatives `g b` of the
cosets `b` of the two-block parahoric subgroup of `GL_n(𝒪_w)`. The edge `(x, b)` of the split
Hecke operator `T_{w,j}` has the point `c(x)` with its component at `w` replaced by `g b · η_j`
(`TauCeti.FramedHermitianSpace.splitHeckeOperator_apply_rep_eq_finsum_parahoric`).

These edges form edge coordinates `TauCeti.FrobeniusCycle.EdgeCoordinates` for the classes: the
origin of `(x, b)` is the class of its point, the change of basis at the origin is the matrix
`g_{x,b} ∈ GL_n(𝒪_w)` with `γ_{x,b}⁻¹ = g_{x,b} η_j⁻¹ (g b)⁻¹` at `w`, `γ_{x,b}` the rational
part of the edge, and the target change of basis is `(g b)⁻¹`. The injectivity that edge
coordinates ask for is `TauCeti.FramedHermitianSpace.eq_and_mk_eq_mk_of_splitEdgeOrigin_eq`. The
action on the remaining tensor factor is left as a parameter.

## Main definitions

* `TauCeti.FramedHermitianSpace.splitEdgeCoordinates`: the edge coordinates of the split Hecke
  operator, with its fields given by `splitEdgeCoordinates_origin`,
  `splitEdgeCoordinates_originChange`, `splitEdgeCoordinates_targetChange` and
  `splitEdgeCoordinates_extra`.

## Main results

* `TauCeti.FramedHermitianSpace.map_splitEdgeCoordinates_originChange`: at `w`, the change of basis
  at the origin of `(x, b)` is `γ_{x,b}⁻¹ · g b · η_j`.

## Provenance

The construction follows `New.Columns.nonempty_heckeEdges`, the field `rationalPart_inv` of the
structure `New.Columns.HeckeEdges`, and the edge coordinates built in the proof of
`New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle`, in
`grh/src/New/UpperBound/Divisibility/HeckeEdges.lean` of grh-lean (revision `72fead1`,
Copyright 2026 Anthropic, PBC, released under the Apache 2.0 license). There the representatives
of the parahoric cosets are `b.out` and the action on the remaining factor is that of the rational
part; here both are parameters, and only integrality at `w` is assumed.
-/

public section

open IsDedekindDomain HeckeRing.GLn IsLocalRing Matrix NumberField
  TauCeti.GeneralLinear TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.FramedHermitianSpace

section EdgeCoordinates

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {s : Fin n → ℤˣ}
  (V : FramedHermitianSpace E s) (J : Subgroup (finiteAdelicUnitaryGroup E (Fin n)))
  (c : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
    (J : Set (finiteAdelicUnitaryGroup E (Fin n))) → finiteAdelicUnitaryGroup E (Fin n))
  (hc : ∀ q, DoubleCoset.mk V.finiteRationalPoints J (c q) = q)
  {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
  (hcw : ∀ q, c q ∈ integralOn E (Fin n) {w}) (hJw : J ≤ integralOn E (Fin n) {w})
  (hJ : sphericalSubgroup E (Fin n) w hw ≤ J)
  (hfree : ∀ q, mackeySubgroup (c q) J V.finiteRationalPoints = ⊥)
  {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
  (hπ : algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E) ϖ = π) (j : ℕ)
  (g : FrobeniusCycle.ParahoricCosets (w.adicCompletionIntegers E) n j →
    GL (Fin n) (w.adicCompletionIntegers E)) (hg : ∀ b, QuotientGroup.mk (g b) = b)
  {R H : Type*} [CommRing R] [Fintype H] [DecidableEq H]
  (μ : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
    (J : Set (finiteAdelicUnitaryGroup E (Fin n))) ×
      FrobeniusCycle.ParahoricCosets (w.adicCompletionIntegers E) n j → GL H R)

include hcw hJw hJ hfree hϖ hπ hg in
/-- **The edge coordinates of the split Hecke operator `T_{w,j}`.** Let the level `J` contain
`K_w` and be integral at `w`, let the representatives `c` be integral at `w`, and let the rational
points act freely on `G_f / J`. For integral representatives `g b` of the parahoric cosets `b`,
the edge `(x, b)` has the point `c(x)` with its component at `w` replaced by `g b · η_j`. Its
origin is `splitEdgeOrigin`, its change of basis at the origin is `splitEdgeOriginChange`, and its
target change of basis is `(g b)⁻¹`. The action `μ` on the remaining factor is a parameter. The
injectivity asked of edge coordinates is `eq_and_mk_eq_mk_of_splitEdgeOrigin_eq`. -/
noncomputable def splitEdgeCoordinates :
    FrobeniusCycle.EdgeCoordinates (w.adicCompletionIntegers E) R
      (DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
        (J : Set (finiteAdelicUnitaryGroup E (Fin n)))) H n j where
  origin e := V.splitEdgeOrigin J c hw e.1 (fun b ↦ (proj E (Fin n) w (c e.1))⁻¹ *
    (GeneralLinearGroup.map (algebraMap _ _) (g b) * minusculeDiag π n j)) e.2
  originChange e := V.splitEdgeOriginChange J c hc hw e.1 (fun b ↦ (proj E (Fin n) w (c e.1))⁻¹ *
    (GeneralLinearGroup.map (algebraMap _ _) (g b) * minusculeDiag π n j)) e.2 (hcw _) hJw
  targetChange b := (g b)⁻¹
  mk_targetChange_inv b := by rw [inv_inv, hg]
  extra := μ
  origin_prodMk_inverseTranspose_injective := by
    rintro ⟨x, b⟩ ⟨x', b'⟩ h
    obtain ⟨horigin, hchange⟩ := Prod.mk.inj h
    obtain ⟨rfl, hb⟩ := V.eq_and_mk_eq_mk_of_splitEdgeOrigin_eq J c hc hw hJw hJ hϖ hπ
      (t := fun b ↦ (proj E (Fin n) w (c x))⁻¹ *
        (GeneralLinearGroup.map (algebraMap _ _) (g b) * minusculeDiag π n j))
      (t' := fun b ↦ (proj E (Fin n) w (c x'))⁻¹ *
        (GeneralLinearGroup.map (algebraMap _ _) (g b) * minusculeDiag π n j))
      (hcw x) (hcw x') (hcw _) (hfree x) (mul_inv_cancel_left _ _) (mul_inv_cancel_left _ _)
      horigin hchange
    simpa [hg] using hb

/-- The origin of the edge `(x, b)` is the class of its point. -/
@[simp]
theorem splitEdgeCoordinates_origin
    (e : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) ×
        FrobeniusCycle.ParahoricCosets (w.adicCompletionIntegers E) n j) :
    (V.splitEdgeCoordinates J c hc hw hcw hJw hJ hfree hϖ hπ j g hg μ).origin e =
      V.splitEdgeOrigin J c hw e.1 (fun b ↦ (proj E (Fin n) w (c e.1))⁻¹ *
        (GeneralLinearGroup.map (algebraMap _ _) (g b) * minusculeDiag π n j)) e.2 :=
  (rfl)

/-- The change of basis at the origin of an edge is `splitEdgeOriginChange`. -/
@[simp]
theorem splitEdgeCoordinates_originChange
    (e : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) ×
        FrobeniusCycle.ParahoricCosets (w.adicCompletionIntegers E) n j) :
    (V.splitEdgeCoordinates J c hc hw hcw hJw hJ hfree hϖ hπ j g hg μ).originChange e =
      V.splitEdgeOriginChange J c hc hw e.1 (fun b ↦ (proj E (Fin n) w (c e.1))⁻¹ *
        (GeneralLinearGroup.map (algebraMap _ _) (g b) * minusculeDiag π n j)) e.2 (hcw _) hJw :=
  (rfl)

/-- The target change of basis of the coset `b` is `(g b)⁻¹`. -/
@[simp]
theorem splitEdgeCoordinates_targetChange
    (b : FrobeniusCycle.ParahoricCosets (w.adicCompletionIntegers E) n j) :
    (V.splitEdgeCoordinates J c hc hw hcw hJw hJ hfree hϖ hπ j g hg μ).targetChange b =
      (g b)⁻¹ :=
  (rfl)

/-- The action on the remaining factor is `μ`. -/
@[simp]
theorem splitEdgeCoordinates_extra :
    (V.splitEdgeCoordinates J c hc hw hcw hJw hJ hfree hϖ hπ j g hg μ).extra = μ :=
  (rfl)

/-- The change of basis at the origin of the edge `(x, b)` is `γ_{x,b}⁻¹ · g b · η_j` at `w`, with
`γ_{x,b}` the rational part of the edge. -/
theorem map_splitEdgeCoordinates_originChange
    (e : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) ×
        FrobeniusCycle.ParahoricCosets (w.adicCompletionIntegers E) n j) :
    GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E))
        ((V.splitEdgeCoordinates J c hc hw hcw hJw hJ hfree hϖ hπ j g hg μ).originChange e) =
      (proj E (Fin n) w (V.finiteRationalEmbedding (V.splitEdgeRationalPart J c hc hw e.1
        (fun b ↦ (proj E (Fin n) w (c e.1))⁻¹ *
          (GeneralLinearGroup.map (algebraMap _ _) (g b) * minusculeDiag π n j)) e.2)))⁻¹ *
        (GeneralLinearGroup.map (algebraMap _ _) (g e.2) * minusculeDiag π n j) := by
  rw [splitEdgeCoordinates_originChange, map_splitEdgeOriginChange, mul_inv_cancel_left]

end EdgeCoordinates

end TauCeti.FramedHermitianSpace
