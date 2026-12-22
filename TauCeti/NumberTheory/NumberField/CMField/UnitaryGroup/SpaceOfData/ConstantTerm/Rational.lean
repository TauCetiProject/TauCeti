/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.RaisesDegree
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ConstantTerm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.MovedSpace
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.RationalInvariance
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Rational

/-!
# Constant terms under rational isometries

Let `V = (J, x)` be a hermitian space with an adelic frame over a CM field `E` containing primitive
fourth and seventh roots of unity, and let `θ` be a bounded form on `𝒮(V)` invariant under the
rational vectors. If a rational isometry `γ` maps an isotropic subspace `Z` to itself, the mean
`Λ₀` of `θ` over `Z(𝔸) / Z(E)` satisfies `Λ₀ (ω(γ) f) = Λ₀ f`, since `γ` acts on `Z(𝔸) / Z(E)` by an
automorphism, which preserves the invariant probability.

For a degree on the coordinates, take `Z` to be the vectors of positive degree. The constant term
of `ω(γ) f` at an adelic vector `w` is then the constant term of `f` at `γ⁻¹ w`. For the space of
maps between hermitian spaces `S` and `T`, and rational isometries `γ` of `S` and `δ` of `T` that do
not lower the degrees, the constant term of `ω_{a,b}(γ g, δ h) f` at `w` is that of
`ω_{a,b}(g, h) f` at `δ⁻¹ w γ`.

## Main results

* `TauCeti.FramedHermitianSpace.subspaceMean_dataWeilRep_rationalEmbedding`: rational isometries
  that map `Z` to itself preserve the mean over `Z(𝔸) / Z(E)`.
* `TauCeti.FramedHermitianSpace.constantTerm_dataWeilRep_rationalEmbedding`: the constant term of
  `ω(γ) f`.
* `TauCeti.FramedHermitianSpace.constantTerm_pairWeilRep_rationalEmbedding_mul`: the constant term
  of `ω_{a,b}(γ g, δ h) f`.

## References

Adapted from `New.Grading.constTerm_mul_of_mem_ratBessel` in
`src/Lib/Weil/Periods/ConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There `γ` lies in a Bessel group, `θ` is the
canonical theta functional and the proof passes through the zero term of a splitting; here `γ` is
any rational isometry that does not lower the degree, `θ` is arbitrary and no splitting is used.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields.HeckeCharacter
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

open ReproducingModel WeilData

section Space

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] {s : n → ℤˣ} (V : FramedHermitianSpace E s) {Φ : CMType E} (W : WeilData Φ)
  {θ : W.spaceOfData s →L[ℂ] ℂ} {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- **Rational isometries preserve the mean over an isotropic subspace.** Let `θ` be a bounded form
on `𝒮(V)` invariant under the rational vectors, and let the rational isometry `γ` map the isotropic
subspace `Z` to itself. For the invariant probability on `Z(𝔸) / Z(E)`, the mean of
`θ (ϱ (x⁻¹ a) f)` over `a ∈ Z(𝔸) / Z(E)` has the same value at `ω(γ) f` as at `f`. -/
theorem subspaceMean_dataWeilRep_rationalEmbedding {Z : Submodule E (n → E)}
    (hZ : ∀ z ∈ Z, ∀ z' ∈ Z, V.gramForm z z' = 0)
    (hθ : ∀ z f, θ (W.dataHeisenbergRep s (V.rationalVectors z) f) = θ f)
    [MeasurableSpace (Z.adelicPoints ⧸ Z.rationalPoints)]
    [BorelSpace (Z.adelicPoints ⧸ Z.rationalPoints)]
    (ν : Measure (Z.adelicPoints ⧸ Z.rationalPoints)) [IsProbabilityMeasure ν]
    [ν.IsAddRightInvariant] {γ : unitaryGroupOf V.gram} (hγ : ∀ z ∈ Z, γ.val.val *ᵥ z ∈ Z)
    (f : W.spaceOfData s) :
    V.subspaceMean W hZ (fun z _ ↦ hθ z) ν (W.dataWeilRep s h₄ h₇ (V.rationalEmbedding γ) f) =
      V.subspaceMean W hZ (fun z _ ↦ hθ z) ν f := by
  -- `γ Z = Z`, as `Z` has finite dimension, so `γ Z(𝔸) = Z(𝔸)`.
  have hmap : Z.map γ.val.val.mulVecLin = Z :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 hγ)
      (Submodule.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2 γ.val.isUnit)
        Z).finrank_eq.symm
  have hmap' := Z.adelicPoints_map_mulVecLin γ.val.val
  rw [hmap] at hmap'
  -- The automorphism `a ↦ γ a` of `Z(𝔸)`, and the map it induces on `Z(𝔸) / Z(E)`.
  let g : Z.adelicPoints →+ Z.adelicPoints :=
    { toFun a := ⟨γ.val.val.map (algebraMap E 𝔸[E]) *ᵥ a,
        hmap'.ge (Submodule.mem_map_of_mem a.property)⟩
      map_zero' := Subtype.ext (mulVec_zero _)
      map_add' a b := Subtype.ext (mulVec_add _ _ _) }
  have hle : Z.rationalPoints ≤ Z.rationalPoints.comap g := by
    intro a ha
    obtain ⟨z, hz, h⟩ := Submodule.mem_rationalPoints_iff.1 ha
    refine Submodule.mem_rationalPoints_iff.2 ⟨γ.val.val *ᵥ z, hγ z hz, funext fun i ↦ ?_⟩
    simp only [g, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← h]
    exact RingHom.map_mulVec _ _ _ i
  have hcont : Continuous g :=
    (Continuous.matrix_mulVec continuous_const continuous_subtypeVal).subtype_mk _
  have hsurj : Function.Surjective g := fun a ↦ by
    obtain ⟨b, hb, h⟩ := hmap'.le a.property
    exact ⟨⟨b, hb⟩, Subtype.ext h⟩
  let φ := QuotientAddGroup.map _ Z.rationalPoints g hle
  have hφ : Continuous φ := QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.1
    (QuotientAddGroup.continuous_mk.comp hcont)
  have hφs : Function.Surjective φ := QuotientAddGroup.map_surjective_of_surjective _ _ _
    (QuotientAddGroup.mk_surjective.comp hsurj) hle
  rw [subspaceMean_apply, subspaceMean_apply,
    ← Measure.integral_comp_eq_of_isAddRightInvariant ν ν φ hφ.measurable hφs
      (V.integrable_apply_dataHeisenbergRep_out W hZ (fun z _ ↦ hθ z) ν _).aestronglyMeasurable]
  congr with q
  have hq : φ q = (g q.out : Z.adelicPoints ⧸ Z.rationalPoints) := by
    conv_lhs => rw [← QuotientAddGroup.out_eq' q]
    exact QuotientAddGroup.map_mk _ _ _ hle _
  have hθ' := (W.isLatticeInvariant_rationalVectors_iff V).2 hθ
  have hx : (V.rationalEmbedding γ)⁻¹ • V.frameCoords.symm (g q.out) = V.frameCoords.symm q.out :=
    inv_smul_eq_iff.2 (V.rationalEmbedding_smul_frameCoords_symm γ q.out).symm
  rw [hq, V.apply_dataHeisenbergRep_out_mk W hZ (fun z _ ↦ hθ z),
    hθ'.apply_dataHeisenbergRep_dataWeilRep_of_mem_rationalPoints W h₄ h₇
      (V.rationalEmbedding_mem_rationalPoints γ), hx]

variable {deg : n → ℤ} (hdeg : ∀ r r', 0 < deg r + deg r' → V.gram r r' = 0)
  (hθ : ∀ z f, θ (W.dataHeisenbergRep s (V.rationalVectors z) f) = θ f)
  [MeasurableSpace ((posDegreeSubspace E deg).adelicPoints ⧸
    (posDegreeSubspace E deg).rationalPoints)]
  [BorelSpace ((posDegreeSubspace E deg).adelicPoints ⧸ (posDegreeSubspace E deg).rationalPoints)]
  (ν : Measure ((posDegreeSubspace E deg).adelicPoints ⧸
    (posDegreeSubspace E deg).rationalPoints)) [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]

/-- **Constant terms under rational isometries.** Let the rational isometry `γ` map the vectors of
positive degree to vectors of positive degree, that is, `γ i j = 0` if `deg i ≤ 0 < deg j`. Then the
constant term of `ω(γ) f` along positive degree at an adelic vector `w` is the constant term of `f`
at `γ⁻¹ w`. -/
theorem constantTerm_dataWeilRep_rationalEmbedding {γ : unitaryGroupOf V.gram}
    (hγ : ∀ i j, deg i ≤ 0 → 0 < deg j → γ.val.val i j = 0) (w : n → 𝔸[E])
    (f : W.spaceOfData s) :
    V.constantTerm W hdeg hθ ν w (W.dataWeilRep s h₄ h₇ (V.rationalEmbedding γ) f) =
      V.constantTerm W hdeg hθ ν (γ⁻¹.val.val.map (algebraMap E 𝔸[E]) *ᵥ w) f := by
  have hstab : ∀ z ∈ posDegreeSubspace E deg, γ.val.val *ᵥ z ∈ posDegreeSubspace E deg := by
    intro z hz
    refine mem_posDegreeSubspace.2 fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rcases le_or_gt (deg j) 0 with hj | hj
    · rw [mem_posDegreeSubspace.1 hz j hj, mul_zero]
    · exact mul_eq_zero_of_left (hγ i j hi hj) _
  have hw : V.frameCoords.symm w =
      V.rationalEmbedding γ • V.frameCoords.symm (γ⁻¹.val.val.map (algebraMap E 𝔸[E]) *ᵥ w) := by
    rw [rationalEmbedding_smul_frameCoords_symm, mulVec_mulVec, ← Matrix.map_mul]
    simp
  rw [constantTerm_eq_subspaceMean, constantTerm_eq_subspaceMean, hw,
    ← W.dataWeilRep_dataHeisenbergRep,
    V.subspaceMean_dataWeilRep_rationalEmbedding W h₄ h₇ _ hθ ν hstab]

end Space

section Hom

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ}
  (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {d : n' → ℤ} {e : n → ℤ}
  (hdeg : ∀ r r' : n' × n, 0 < d r.1 - e r.2 + (d r'.1 - e r'.2) → (S.hom T).gram r r' = 0)
  (hθ : ∀ z f, θ (W.dataHeisenbergRep _ ((S.hom T).rationalVectors z) f) = θ f)
  [MeasurableSpace ((posDegreeSubspace E fun r : n' × n ↦ d r.1 - e r.2).adelicPoints ⧸
    (posDegreeSubspace E fun r : n' × n ↦ d r.1 - e r.2).rationalPoints)]
  [BorelSpace ((posDegreeSubspace E fun r : n' × n ↦ d r.1 - e r.2).adelicPoints ⧸
    (posDegreeSubspace E fun r : n' × n ↦ d r.1 - e r.2).rationalPoints)]
  (ν : Measure ((posDegreeSubspace E fun r : n' × n ↦ d r.1 - e r.2).adelicPoints ⧸
    (posDegreeSubspace E fun r : n' × n ↦ d r.1 - e r.2).rationalPoints))
  [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]

/-- **Constant terms of the Weil representation of a pair under rational isometries.** Let `e` and
`d` be degrees on the coordinates of `S` and `T`, and let the rational isometries `γ` of `S` and
`δ` of `T` not lower them. The constant term of `ω_{a,b}(γ g, δ h) f` along the entries of positive
degree `d(i) - e(j)`, at an adelic map `w`, is the constant term of `ω_{a,b}(g, h) f` at
`δ⁻¹ w γ`. -/
theorem constantTerm_pairWeilRep_rationalEmbedding_mul {γ : unitaryGroupOf S.gram}
    {δ : unitaryGroupOf T.gram} (hγ : RaisesDegree e 0 γ.val.val)
    (hδ : RaisesDegree d 0 δ.val.val) (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s')
    (w : Matrix n' n 𝔸[E]) (f : W.spaceOfData (pairSigns s' s)) :
    (S.hom T).constantTerm W hdeg hθ ν (fun r ↦ w r.1 r.2)
        (W.pairWeilRep s s' a b h₄ h₇ (S.rationalEmbedding γ * g, T.rationalEmbedding δ * h) f) =
      (S.hom T).constantTerm W hdeg hθ ν
        (fun r ↦ (δ⁻¹.val.val.map (algebraMap E 𝔸[E]) * w *
          γ.val.val.map (algebraMap E 𝔸[E])) r.1 r.2)
        (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) := by
  have hS := S.gram.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).1 S.isUnit_gram)
  -- `k = δ ⊗ (γ⁻¹)ᵀ` is the rational isometry `x ↦ δ x γ⁻¹` of `Hom(S, T)`.
  let k : unitaryGroupOf (S.hom T).gram :=
    ⟨GeneralLinearGroup.kroneckerHom (δ.val, GeneralLinearGroup.inverseTranspose γ.val), by
      have h := (unitaryGroupOf.dualPairHom hS (γ, δ)).property
      rwa [unitaryGroupOf.coe_dualPairHom, ← gram_hom] at h⟩
  have hk : k.val.val = δ.val.val ⊗ₖ (γ⁻¹.val.val)ᵀ := by
    simp only [k, GeneralLinearGroup.coe_kroneckerHom, GeneralLinearGroup.coe_inverseTranspose,
      InvMemClass.coe_inv]
  have hk' : k⁻¹.val.val = δ⁻¹.val.val ⊗ₖ (γ.val.val)ᵀ := by
    simp only [k, InvMemClass.coe_inv, ← map_inv, Prod.inv_mk, GeneralLinearGroup.coe_kroneckerHom,
      GeneralLinearGroup.coe_inverseTranspose, inv_inv]
  have hγ' : RaisesDegree e 0 γ⁻¹.val.val := by simpa using hγ.inv
  rw [pairWeilRep_mul_of_mem_rationalPoints W a b h₄ h₇ (S.rationalEmbedding_mem_rationalPoints γ)
      (T.rationalEmbedding_mem_rationalPoints δ), ← rationalEmbedding_hom S T (k := k) rfl,
    (S.hom T).constantTerm_dataWeilRep_rationalEmbedding W h₄ h₇ hdeg hθ ν (γ := k)]
  · have hw : k⁻¹.val.val.map (algebraMap E 𝔸[E]) *ᵥ (fun r : n' × n ↦ w r.1 r.2) = fun r ↦
        (δ⁻¹.val.val.map (algebraMap E 𝔸[E]) * w * γ.val.val.map (algebraMap E 𝔸[E])) r.1 r.2 := by
      ext1 r
      rw [hk', mul_mul_apply_eq_sum_kronecker_transpose]
      simp only [mulVec, dotProduct, map_apply, kroneckerMap_apply, transpose_apply, map_mul]
    rw [hw]
  · intro i j hi hj
    rw [hk, kroneckerMap_apply, transpose_apply]
    rcases lt_or_ge (d i.1) (d j.1) with hd | hd
    · rw [hδ.apply_eq_zero (by omega), zero_mul]
    · rw [hγ'.apply_eq_zero (by omega), mul_zero]

end Hom

end TauCeti.FramedHermitianSpace
