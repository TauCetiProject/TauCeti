/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Weight
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.FinitePart
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.SchurJet
public import TauCeti.RepresentationTheory.Coinduced.KernelLift

/-!
# The jet kernel of a definite pair

Let `S`, `T` be hermitian spaces of ranks `n`, `n'` over a CM field `E` with adelic frames whose
signs are all `+1`, `a`, `b` automorphic characters of `U(1)` of weights `γ`, `γ'`, and `θ` a
bounded linear form on the space of data that is invariant under the rational vectors of
`Hom(S, T)`. Let `μ` be a family of Young diagrams at the infinite places. For a datum `f` and
`c : ℂ` write `J(f)` for the Schur jet matrix of the jet series `J_c(f)`.

For rational points `g` of `U(S)` and `h` of `U(T)`,

`J(ω_{a,b}((1, g_f), (1, h_f)) f) ρ_{γ'}(g_∞) = ρ_γ(h_∞) J(f)`,

where `ρ_e` is the matrix of the weight `(μ, e)` (`TauCeti.CMType.schurWeightRep`). So `f ↦ J(f)` is
a kernel (`Representation.CoindKernel`) on the finite part of the space of data, from the
algebraic modular forms of weight `(μ, γ')` on `S` to those of weight `(μ, γ)` on `T`. Its lift is
`Representation.CoindKernel.lift`.

## Main definitions

* `TauCeti.WeilData.jetKernel`: the kernel `f ↦ J(f)`.

## Main results

* `TauCeti.WeilData.prodSchurJetMatrix_jetSeries_pairWeilRep_ofFinite_mul_of_mem_rationalPoints`:
  the equivariance of the Schur jet matrix under rational points.
* `TauCeti.FramedHermitianSpace.coords_coefficientRep_schurWeightRep`: the rational points on the
  coefficients of a weight, in tableau coordinates.
* `TauCeti.WeilData.coords_jetKernel_toHom_apply`: the kernel in tableau coordinates.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), 61–93, for algebraic modular
  forms on groups whose arithmetic subgroups are finite, such as definite unitary groups.
* V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform,
  part I*, Comm. Pure Appl. Math. 14 (1961), 187–214, for the pairing of the Fock space, by which
  theta values at polynomial vectors are Taylor coefficients.

## Attribution

Adapted from `New.thetaKernel` in `src/Lib/Weil/CompactLift/ThetaKernelDefs.lean` of the community
Riemann Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
`bc0e48a9c6`, Apache 2.0), which descends from grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC). There the spaces are the standard definite spaces, `θ`
is their theta functional, and the weight goes up from rank `n` to rank `n'`. Here the frames are
arbitrary, `θ` is any bounded form invariant under the rational vectors, and one family of diagrams
serves both ranks.
-/

public section
noncomputable section

open NumberField NumberField.IsCMField Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open TauCeti.DualWeylModule

namespace TauCeti

open adelicUnitaryGroup

/-- **Rational points on the coefficients of a weight, in tableau coordinates.** A rational point
`g` of `S` acts on the coordinates of a vector of weight `(μ, e)` by the matrix of
`TauCeti.DualWeylModule.prodSchurRep` at the entrywise conjugates of the components of `g_∞`. -/
theorem FramedHermitianSpace.coords_coefficientRep_schurWeightRep {E : Type*} [Field E]
    [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)] {n : ℕ} (Φ : CMType E)
    (S : FramedHermitianSpace E (1 : Fin n → ℤˣ)) (μ : InfinitePlace E → YoungDiagram)
    (e : InfinitePlace E → ℤ) [∀ w, DecidableEq (BoundedSSYT n (μ w))] (g : unitaryGroupOf S.gram)
    (v : WeylCoord (fun _ : InfinitePlace E ↦ n) μ) :
    (S.coefficientRep (Φ.schurWeightRep n μ e) g v).coords =
      (prodSchurRep (N := fun _ ↦ n) μ e fun w ↦ GeneralLinearGroup.map (starRingEnd ℂ)
        (Φ.unitaryAt w 1 (infinitePart E 1 (S.rationalEmbedding g)) : GL (Fin n) ℂ)).val *ᵥ
          v.coords := by
  rw [S.coefficientRep_apply, Φ.coords_schurWeightRep_apply, S.infinitePart_rationalEmbedding]

namespace WeilData

open ReproducingModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : ℕ} [DecidableEq (InfinitePlace E)] (μ : InfinitePlace E → YoungDiagram)
  {a b : normOneAutomorphicCharacters E} {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {γ γ' : InfinitePlace E → ℤ}
  [∀ w, DecidableEq (BoundedSSYT n (μ w))] [∀ w, DecidableEq (BoundedSSYT n' (μ w))]
  {S : FramedHermitianSpace E (1 : Fin n → ℤˣ)} {T : FramedHermitianSpace E (1 : Fin n' → ℤˣ)}
  {θ : W.spaceOfData (pairSigns (1 : Fin n' → ℤˣ) (1 : Fin n → ℤˣ)) →L[ℂ] ℂ}

/-- **Rational points on the Schur jet matrix.** Let `θ` be invariant under the rational vectors of
`Hom(S, T)` and let `a`, `b` have weights `γ`, `γ'` on norm-one ideles with trivial finite part.
For rational points `g` of `S` and `h` of `T`, the Schur jet matrix of the jet series of
`ω_{a,b}((1, g_f), (1, h_f)) f`, times `ρ_{γ'}(g_∞)`, is `ρ_γ(h_∞)` times that of `f`. -/
theorem prodSchurJetMatrix_jetSeries_pairWeilRep_ofFinite_mul_of_mem_rationalPoints
    (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter γ u)
    (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (b.val u : ℂ) = Φ.normOneWeightCharacter γ' u)
    (c : ℂ) {g : adelicUnitaryGroup E (1 : Fin n → ℤˣ)} {h : adelicUnitaryGroup E (1 : Fin n' → ℤˣ)}
    (hg : g ∈ S.rationalPoints) (hh : h ∈ T.rationalPoints)
    (f : W.spaceOfData (pairSigns (1 : Fin n' → ℤˣ) (1 : Fin n → ℤˣ))) :
    prodSchurJetMatrix μ (W.jetSeries θ c (W.pairWeilRep 1 1 a b h₄ h₇
          (ofFinite E 1 (adelicUnitaryGroup.finitePart E 1 g),
            ofFinite E 1 (adelicUnitaryGroup.finitePart E 1 h)) f)) *
        (prodSchurRep (N := fun _ ↦ n) μ γ' fun w ↦ GeneralLinearGroup.map (starRingEnd ℂ)
          (Φ.unitaryAt w 1 (infinitePart E 1 g) : GL (Fin n) ℂ)).val =
      (prodSchurRep (N := fun _ ↦ n') μ γ fun w ↦ GeneralLinearGroup.map (starRingEnd ℂ)
          (Φ.unitaryAt w 1 (infinitePart E 1 h) : GL (Fin n') ℂ)).val *
        prodSchurJetMatrix μ (W.jetSeries θ c f) := by
  -- `ρ_γ(h_∞⁻¹)` is inverse to `ρ_γ(h_∞)`.
  have hinv : (prodSchurRep (N := fun _ ↦ n') μ γ fun w ↦ GeneralLinearGroup.map (starRingEnd ℂ)
        (Φ.unitaryAt w 1 (infinitePart E 1 h)⁻¹ : GL (Fin n') ℂ)) =
      (prodSchurRep (N := fun _ ↦ n') μ γ fun w ↦ GeneralLinearGroup.map (starRingEnd ℂ)
        (Φ.unitaryAt w 1 (infinitePart E 1 h) : GL (Fin n') ℂ))⁻¹ := by
    refine (congrArg (prodSchurRep (N := fun _ ↦ n') μ γ) (funext fun w ↦ ?_)).trans (map_inv _ _)
    rw [Pi.inv_apply, map_inv, Subgroup.coe_inv, map_inv]
  -- So it is enough to compute `ρ_γ(h_∞⁻¹) (J' ρ_{γ'}(g_∞))`, with `J'` the matrix on the left.
  let := (prodSchurRep (N := fun _ ↦ n') μ γ fun w ↦ GeneralLinearGroup.map (starRingEnd ℂ)
    (Φ.unitaryAt w 1 (infinitePart E 1 h) : GL (Fin n') ℂ)).invertible
  refine (Matrix.inv_mul_eq_iff_eq_mul_of_invertible _ _ _).1 ?_
  rw [← Matrix.coe_units_inv, ← hinv, ← Matrix.mul_assoc]
  -- Compare the coefficients at `A` and `ξ`: both are theta values, and `θ` absorbs `(g, h)`.
  refine Matrix.ext_of_mulVec_single fun U ↦ dotProduct_eq _ _ fun A ↦ ?_
  have h₁ := W.pow_mul_map_pairWeilRep_realIntegrated_polyVector_prodSchurCoeffPoly μ a b
    h₄ h₇ ha hb θ c (g, h) A (Pi.single U 1) f
  have h₂ := W.apply_pairWeilRep_mul_of_mem_rationalPoints (a := a) (b := b) (h₄ := h₄) (h₇ := h₇)
    hθ hg hh 1 1 (W.realIntegrated (pairSigns 1 1)
      (Fock.polyVector (Fock.blockSign (InfinitePlace E) (pairSigns 1 1))
        (prodSchurCoeffPoly μ A (Pi.single U 1))) f)
  rw [mul_one, mul_one, ← Prod.one_eq_mk, map_one, one_apply_eq_self] at h₂
  rw [h₂, W.pow_mul_map_realIntegrated_polyVector_prodSchurCoeffPoly] at h₁
  rw [dotProduct_comm, dotProduct_comm _ A, h₁, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc]

omit [IsCMField E] [∀ w, DecidableEq (BoundedSSYT n' (μ w))] in
/-- A matrix, read as a linear map between coordinate spaces of Weyl modules, multiplies the
coordinates. -/
private theorem coords_arrowCongr_toLin'
    (M : Matrix (∀ w, BoundedSSYT n' (μ w)) (∀ w, BoundedSSYT n (μ w)) ℂ)
    (v : WeylCoord (fun _ : InfinitePlace E ↦ n) μ) :
    ((WeylCoord.toCoords _ μ).symm.arrowCongr (WeylCoord.toCoords _ μ).symm (Matrix.toLin' M)
      v).coords = M *ᵥ v.coords := by
  rw [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_symm, Matrix.toLin'_apply',
    Matrix.mulVecLin_apply, WeylCoord.toCoords_apply, WeylCoord.toCoords_symm_apply]

variable (a b) in
/-- The **jet kernel** of a definite pair: the kernel `f ↦ J(f)` on the finite part of the space of
data, where `J(f)` is the Schur jet matrix of the jet series `J_c(f)`, read as a linear map from
the coefficients of weight `(μ, γ')` in rank `n` to those of weight `(μ, γ)` in rank `n'`. The
finite points act on the data by the Weil representation of the pair. -/
def jetKernel (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter γ u)
    (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (b.val u : ℂ) = Φ.normOneWeightCharacter γ' u)
    (c : ℂ) :
    Representation.CoindKernel S.finiteRationalEmbedding T.finiteRationalEmbedding
      (S.coefficientRep (Φ.schurWeightRep n μ γ')) (T.coefficientRep (Φ.schurWeightRep n' μ γ))
      (W.finitePart (pairSigns (1 : Fin n' → ℤˣ) (1 : Fin n → ℤˣ))) where
  ω := W.finitePairWeilRep 1 1 a b h₄ h₇
  toHom := ((WeylCoord.toCoords _ μ).symm.arrowCongr (WeylCoord.toCoords _ μ).symm).toLinearMap ∘ₗ
    Matrix.toLin'.toLinearMap ∘ₗ prodSchurJetMatrix μ ∘ₗ W.jetSeries θ c ∘ₗ
      (W.finitePart (pairSigns 1 1)).subtype
  toHom_equivariant g h f v := by
    have key := W.prodSchurJetMatrix_jetSeries_pairWeilRep_ofFinite_mul_of_mem_rationalPoints
      μ h₄ h₇ hθ ha hb c (S.rationalEmbedding_mem_rationalPoints g)
      (T.rationalEmbedding_mem_rationalPoints h) f
    rw [S.finitePart_rationalEmbedding, T.finitePart_rationalEmbedding] at key
    refine WeylCoord.ext ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply,
      coords_arrowCongr_toLin', FramedHermitianSpace.coords_coefficientRep_schurWeightRep,
      coe_finitePairWeilRep_apply, mulVec_mulVec, key]
  isSmooth := inferInstance

section

variable (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
  (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
    IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter γ u)
  (hb : ∀ u : normOneIdeles (maximalRealSubfield E) E,
    IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (b.val u : ℂ) = Φ.normOneWeightCharacter γ' u)
  (c : ℂ)

/-- The finite points act on the data of the jet kernel by the Weil representation of the pair. -/
@[simp]
theorem jetKernel_omega :
    (W.jetKernel μ a b h₄ h₇ hθ ha hb c).ω = W.finitePairWeilRep 1 1 a b h₄ h₇ :=
  (rfl)

/-- In tableau coordinates the jet kernel is multiplication by the Schur jet matrix of the jet
series. -/
@[simp]
theorem coords_jetKernel_toHom_apply
    (f : W.finitePart (pairSigns (1 : Fin n' → ℤˣ) (1 : Fin n → ℤˣ)))
    (v : WeylCoord (fun _ : InfinitePlace E ↦ n) μ) :
    ((W.jetKernel μ a b h₄ h₇ hθ ha hb c).toHom f v).coords =
      prodSchurJetMatrix μ (W.jetSeries θ c f) *ᵥ v.coords := by
  simp only [jetKernel, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply,
    coords_arrowCongr_toLin']

end

end WeilData

end TauCeti
