/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.DoubledDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Doubling
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Lagrangian
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom.RationalVectors

/-!
# Zero terms of doubled data along graphs

Let `E` be a CM field with Weil data `W`, `V = (J, x)` and `T = (J_T, x_T)` hermitian spaces with
adelic frames of signs `s` on `n` and `s′` on `n′`, and `u` a unit of `Ô` with `conj u · u = -1`,
so that `V ⊕ V⁻` has Gram matrix `diag(J, −J)` (`TauCeti.FramedHermitianSpace.neg`). Every
rational isometry `δ` of `V` gives a complete splitting of `V ⊕ V⁻` whose Lagrangian is the graph
`{(δ y, y)}` (`TauCeti.FramedHermitianSpace.graphSplitting`).

Let `θ` be a theta functional of `Hom(V, T)` and `Θ` a form on the data of `Hom(V ⊕ V⁻, T)` with
`Θ(f ⊠ c D f′) = conj θ(f′) · θ(f)` on doubled data (`TauCeti.WeilData.doubledDatum`); such a form
is invariant under the rational vectors of `Hom(V ⊕ V⁻, T)`
(`TauCeti.WeilData.isLatticeInvariant_of_apply_doubledDatum`). The zero term of `Θ` along the graph
of `δ` at the doubled datum of `f′` and `f` is the matrix coefficient `⟨f′, ω_{a,b}(ε, 1) f⟩` at the
rational point `ε = −δ⁻¹`.

For the proof, let `x_H` be the adelic frame of `Hom(V ⊕ V⁻, T)` and `k_H` the frame `k` of the
splitting of `Hom(V ⊕ V⁻, T)` induced by the graph splitting. The zero term is the mean of
`Θ(ϱ(x_H⁻¹ k_H b) (f ⊠ c D f′))` over `b ∈ 𝔸^{n′ × n} / E^{n′ × n}`
(`Matrix.CompleteSplitting.mixedValue_zero_apply`). For `y = −x_T⁻¹ J_T⁻¹ b J x`, the vector
`x_H⁻¹ k_H b` has the part `y · x⁻¹ ε x` on `V` and the part `(y_∞, u y_f)` on `V⁻`, which
`x ↦ (x_∞, u⁻¹ x_f)` carries to `y`. So the integrand is `conj θ(ϱ(y) f′) · θ(ϱ(y) ω(ε, 1) f)`, and
its mean along the cover `b ↦ y` of `𝔸^{n′ × n} / Λ_{Hom(V, T)}` is `⟨f′, ω(ε, 1) f⟩`
(`TauCeti.ReproducingModel.IsThetaFunctional.innerSL_eq_integral_of_cover`).

## Main results

* `TauCeti.WeilData.zeroTerm_graphSplitting_doubledDatum`: the zero term along the graph of `δ`
  at the doubled datum of `f′` and `f` is `⟨f′, ω_{a,b}(ε, 1) f⟩` for `δ ε = −1`.
* `TauCeti.WeilData.zeroTerm_graphSplitting_doubledDatum_pairWeilRep`: at the doubled datum of
  `ω_{a,b}(g′, 1) f′` and `ω_{a,b}(g, 1) f` it is `⟨f′, ω_{a,b}(g′⁻¹ ε g, 1) f⟩`.

## Attribution

Adapted from `New.SiegelWeil.rho_fromCols_boxProd`, `New.SiegelWeil.zeroTerm_graphSplitting` and
`New.SiegelWeil.zeroTerm_graphSplitting_doubleDatum` in
`src/Lib/SiegelWeil/RallisInner/Doubling.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended
from https://github.com/lsernau/grh-lean). There the graph is `{(δ y, −y)}` and the zero term is
computed pointwise on functions, with the canonical theta functionals; here the graph is
`{(δ y, y)}` (`TauCeti.IsotropicSplitting.graph`), so the rational point is `−δ⁻¹`, the forms are
parameters, and the zero term is computed as a mean of theta functions along a cover.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField MeasureTheory
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing ComplexConjugate Kronecker

namespace TauCeti

namespace WeilData

open ReproducingModel FramedHermitianSpace

/-- The frame of the graph splitting in `Hom(V ⊕ V⁻, T)` at one component of the adeles: with
`δᴴ J = −J ε`, `Y = −P B J x` and a second frame `x′ = κ x`, the product
`P B ((δ; 1)ᴴ diag(J, −J)) diag(x, x′)` is `(Y x⁻¹ ε x, κ Y)`. -/
private theorem mul_map_graph_frame_mul_fromBlocks {E R : Type*} [Field E] [StarRing E]
    [CommRing R]
    (φ : E →+* R) {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n']
    {J δ ε : Matrix n n E} (h : δᴴ * J = -(J * ε)) (P : Matrix n' n' R) (B : Matrix n' n R)
    (x : GL n R) (κ : R) {x' : Matrix n n R} (hx' : x' = κ • (x : Matrix n n R))
    {εR : Matrix n n R} (hεR : εR = ε.map φ) :
    P * B * (((fromRows δ 1)ᴴ * fromBlocks J 0 0 (-J)).map φ *
        fromBlocks (x : Matrix n n R) 0 0 x') =
      fromCols (-P * B * (J.map φ * (x : Matrix n n R)) *
          (((x⁻¹ : GL n R) : Matrix n n R) * εR * (x : Matrix n n R)))
        (κ • (-P * B * (J.map φ * (x : Matrix n n R)))) := by
  subst hx' hεR
  simp only [conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_one,
    fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, h, fromCols_map,
    mul_fromCols, Matrix.map_neg _ (map_neg φ), Matrix.map_mul]
  congr 1
  · simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
      mul_mul_cancel_left_of_mul_eq_one (Units.mul_inv x)]
  · simp only [Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, smul_neg, Matrix.mul_assoc]

section Cover

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ}
  (V : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')

/-- The cover `y(B) = −x_T⁻¹ J_T⁻¹ B J x` of `𝔸^{n′ × n} / Λ_{Hom(V, T)}`, on adelic `n′ × n`
matrices read as vectors. -/
private def graphCover :
    ((n' × n → E∞) × (n' × n → 𝔸ᶠ[E])) →ₜ+ ((n' × n → E∞) × (n' × n → 𝔸ᶠ[E])) :=
  Prod.adelicMulVec
    ((-(((T.frame.1⁻¹ : GL n' E∞) : Matrix n' n' E∞) * T.gram⁻¹.map (algebraMap E E∞))) ⊗ₖ
        (V.gram.map (algebraMap E E∞) * (V.frame.1 : Matrix n n E∞))ᵀ,
      (-(((T.frame.2⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) *
          T.gram⁻¹.map (algebraMap E 𝔸ᶠ[E]))) ⊗ₖ
        (V.gram.map (algebraMap E 𝔸ᶠ[E]) * (V.frame.2 : Matrix n n 𝔸ᶠ[E]))ᵀ)

/-- The cover at the vector of the adelic matrix `B` is the vector of `−x_T⁻¹ J_T⁻¹ B J x`. -/
private theorem graphCover_adelicUncurry
    (B : Matrix n' n (InfiniteAdeleRing E) × Matrix n' n 𝔸ᶠ[E]) :
    graphCover V T (adelicUncurry E n' n B) = adelicUncurry E n' n
      (-(((T.frame.1⁻¹ : GL n' E∞) : Matrix n' n' E∞) * T.gram⁻¹.map (algebraMap E E∞)) * B.1 *
          (V.gram.map (algebraMap E E∞) * (V.frame.1 : Matrix n n E∞)),
        -(((T.frame.2⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) *
            T.gram⁻¹.map (algebraMap E 𝔸ᶠ[E])) * B.2 *
          (V.gram.map (algebraMap E 𝔸ᶠ[E]) * (V.frame.2 : Matrix n n 𝔸ᶠ[E]))) := by
  rw [graphCover, adelicMulVec_kronecker_adelicUncurry, transpose_transpose, transpose_transpose]

/-- The cover carries the rational vectors `E^{n′ × n}` to those of `Hom(V, T)`: the rational
matrix `C` goes to the rational vector of `−J_T⁻¹ C J`. -/
private theorem graphCover_le : (standard E (n' × n)).rationalVectors.range ≤
    (V.hom T).rationalVectors.range.comap (graphCover V T : _ →+ _) := by
  rintro _ ⟨γ, rfl⟩
  have hγ : (standard E (n' × n)).rationalVectors γ = adelicUncurry E n' n
      ((of fun i j ↦ γ (i, j)).map (algebraMap E _),
        (of fun i j ↦ γ (i, j)).map (algebraMap E _)) := by
    rw [rationalVectors_standard, adelicUncurry_map]
    -- `of fun i j ↦ γ (i, j)` is `γ` read as a matrix, so both sides are the same vector.
    rfl
  rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range]
  refine ⟨vec (-(T.gram⁻¹ * of (fun i j ↦ γ (i, j)) * V.gram))ᵀ, ?_⟩
  rw [AddMonoidHom.coe_ofClass, hγ, graphCover_adelicUncurry, rationalVectors_hom]
  refine congrArg _ (Prod.ext ?_ ?_)
  · simp only [Matrix.map_neg _ (map_neg (algebraMap E E∞)), Matrix.map_mul, coe_units_inv,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · simp only [Matrix.map_neg _ (map_neg (algebraMap E 𝔸ᶠ[E])), Matrix.map_mul, coe_units_inv,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- The cover is onto `𝔸^{n′ × n} / Λ_{Hom(V, T)}`. -/
private theorem graphCover_surjective : Function.Surjective fun w ↦
    (graphCover V T w : ((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (V.hom T).rationalVectors.range) := by
  have hJT' {R : Type} [CommRing R] (φ : E →+* R) : T.gram⁻¹.map φ * T.gram.map φ = 1 :=
    GeneralLinearGroup.coe_map_inv_mul_map φ T.isUnit_gram.unit
  have hJV' {R : Type} [CommRing R] (φ : E →+* R) : V.gram⁻¹.map φ * V.gram.map φ = 1 :=
    GeneralLinearGroup.coe_map_inv_mul_map φ V.isUnit_gram.unit
  intro q
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨X, rfl⟩ := (adelicUncurry E n' n).surjective w
  refine ⟨adelicUncurry E n' n
    (-(T.gram.map (algebraMap E E∞) * (T.frame.1 : Matrix n' n' E∞)) * X.1 *
        (((V.frame.1⁻¹ : GL n E∞) : Matrix n n E∞) * V.gram⁻¹.map (algebraMap E E∞)),
      -(T.gram.map (algebraMap E 𝔸ᶠ[E]) * (T.frame.2 : Matrix n' n' 𝔸ᶠ[E])) * X.2 *
        (((V.frame.2⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
          V.gram⁻¹.map (algebraMap E 𝔸ᶠ[E]))), ?_⟩
  simp only
  rw [graphCover_adelicUncurry]
  congr 2
  refine Prod.ext ?_ ?_ <;>
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc,
    mul_mul_cancel_left_of_mul_eq_one (hJT' (algebraMap E (InfiniteAdeleRing E))),
    mul_mul_cancel_left_of_mul_eq_one (hJT' (algebraMap E 𝔸ᶠ[E])),
    mul_mul_cancel_left_of_mul_eq_one (hJV' (algebraMap E (InfiniteAdeleRing E))),
    mul_mul_cancel_left_of_mul_eq_one (hJV' (algebraMap E 𝔸ᶠ[E])),
    mul_mul_cancel_left_of_mul_eq_one (Units.inv_mul T.frame.1),
    mul_mul_cancel_left_of_mul_eq_one (Units.inv_mul T.frame.2), Units.inv_mul, Matrix.mul_one]

/-- For rational isometries `δ`, `ε` of `V` with `δ ε = −1`, `δᴴ J = −J ε`. -/
private theorem conjTranspose_mul_gram_of_mul_eq_neg_one {δ ε : unitaryGroupOf V.gram}
    (hδε : ((δ : GL n E) : Matrix n n E) * ((ε : GL n E) : Matrix n n E) = -1) :
    (((δ : GL n E) : Matrix n n E))ᴴ * V.gram = -(V.gram * ((ε : GL n E) : Matrix n n E)) := by
  have h := mem_unitaryGroupOf_iff.1 δ.property
  rw [star_eq_conjTranspose] at h
  calc (((δ : GL n E) : Matrix n n E))ᴴ * V.gram
      = -((((δ : GL n E) : Matrix n n E))ᴴ * V.gram *
          (((δ : GL n E) : Matrix n n E) * ((ε : GL n E) : Matrix n n E))) := by
        rw [hδε, Matrix.mul_neg, Matrix.mul_one, neg_neg]
    _ = -(V.gram * ((ε : GL n E) : Matrix n n E)) := by rw [← Matrix.mul_assoc, h]

end Cover

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} [DecidableEq (InfinitePlace E)]
  {u : (FiniteAdeleRing.integralAdeles (𝓞 E) E)ˣ} (hu : star u * u = -1)
  {V : FramedHermitianSpace E s} {T : FramedHermitianSpace E s'}

/-- The frame of the splitting of `Hom(V ⊕ V⁻, T)` induced by the graph splitting of `δ`, for
`δ ε = −1`: at the vector of `B` it has the part `(ε, 1)⁻¹ · y = y · x⁻¹ ε x` on `V` and the part
`(y_∞, u y_f)` on `V⁻`, for `y = −x_T⁻¹ J_T⁻¹ B J x`. -/
private theorem kVec_graphSplitting {δ ε : unitaryGroupOf V.gram}
    (hδε : ((δ : GL n E) : Matrix n n E) * ((ε : GL n E) : Matrix n n E) = -1)
    (B : Matrix n' n (InfiniteAdeleRing E) × Matrix n' n 𝔸ᶠ[E]) :
    (((V.graphSplitting (coe_star_mul_self_eq_neg_one hu) δ).copy rfl
        gram_standard).homSource T).kVec (adelicUncurry E n' n B) =
      adelicSplitEquiv E ((Equiv.prodSumDistrib n' n n).symm.trans
          ((Equiv.refl n').prodCongr (Equiv.refl (n ⊕ n))))
        ((adelicUnitaryGroup.onHom E s s' (V.rationalEmbedding ε, 1))⁻¹ •
            graphCover V T (adelicUncurry E n' n B),
          (W.negSource hu (pairSigns_neg_right s' s)).equiv.symm
            (graphCover V T (adelicUncurry E n' n B))) := by
  have hJT {R : Type} [CommRing R] (φ : E →+* R) : T.gram.map φ * T.gram⁻¹.map φ = 1 :=
    GeneralLinearGroup.coe_map_mul_map_inv φ T.isUnit_gram.unit
  have hB : B = (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _) *
        ((((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * T.gram⁻¹.map (algebraMap E _)) * B.1),
      T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _) *
        ((((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * T.gram⁻¹.map (algebraMap E _)) *
          B.2)) := by
    refine Prod.ext ?_ ?_ <;>
    simp only [Matrix.mul_assoc, mul_mul_cancel_left_of_mul_eq_one (Units.mul_inv T.frame.1),
      mul_mul_cancel_left_of_mul_eq_one (Units.mul_inv T.frame.2),
      mul_mul_cancel_left_of_mul_eq_one (hJT (algebraMap E (InfiniteAdeleRing E))),
      mul_mul_cancel_left_of_mul_eq_one (hJT (algebraMap E 𝔸ᶠ[E]))]
  have hδJ := conjTranspose_mul_gram_of_mul_eq_neg_one V hδε
  rw [graphCover_adelicUncurry, negSource_equiv_symm_apply, ← map_inv, Prod.inv_mk, inv_one,
    adelicUnitaryGroup.onHom_smul_adelicUncurry]
  have hkv := IsotropicSplitting.homSource_kVec
    ((V.graphSplitting (coe_star_mul_self_eq_neg_one hu) δ).copy rfl gram_standard) T
    ((((T.frame.1⁻¹ : GL n' E∞) : Matrix n' n' E∞) * T.gram⁻¹.map (algebraMap E E∞)) * B.1,
      (((T.frame.2⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) *
        T.gram⁻¹.map (algebraMap E 𝔸ᶠ[E])) * B.2)
  dsimp only at hkv
  conv_lhs => rw [hB]
  rw [hkv]
  have hu' (Y : Matrix n' n (InfiniteAdeleRing E) × Matrix n' n 𝔸ᶠ[E]) :
      ((adelicUncurry E n' n Y).1, u • (adelicUncurry E n' n Y).2) =
        adelicUncurry E n' n
          (Y.1, ((u : FiniteAdeleRing.integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) • Y.2) := by
    ext q <;> obtain ⟨i, j⟩ := q <;>
      simp [adelicUncurry_apply, Matrix.vec, Units.smul_def, Subalgebra.smul_def]
  rw [hu', adelicSplitEquiv_adelicUncurry]
  simp only [IsotropicSplitting.lCoord_def, IsotropicSplitting.copy_k, graphSplitting_k,
    gram_sum, gram_neg, frame_sum, coe_fromBlocksGL,
    frame_fst_neg, val_frame_snd_neg, coe_rationalEmbedding, Units.val_mul,
    OneMemClass.coe_one, Prod.fst_one, Prod.snd_one, Units.val_one, Matrix.one_mul,
    InvMemClass.coe_inv, Prod.fst_inv, Prod.snd_inv, inv_inv]
  congr 2
  · rw [mul_map_graph_frame_mul_fromBlocks (algebraMap E E∞) hδJ _ _ _ 1 (one_smul E∞ _).symm
      (εR := (GeneralLinearGroup.map (algebraMap E E∞) (ε : GL n E) : Matrix n n E∞))
      (Matrix.ext fun i j ↦ GeneralLinearGroup.map_apply _ i j _), one_smul]
  · rw [mul_map_graph_frame_mul_fromBlocks (algebraMap E 𝔸ᶠ[E]) hδJ _ _ _ _ rfl
      (εR := (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (ε : GL n E) : Matrix n n 𝔸ᶠ[E]))
      (Matrix.ext fun i j ↦ GeneralLinearGroup.map_apply _ i j _)]

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- **The zero term along a graph at a doubled datum.** Let `θ` be a theta functional of
`Hom(V, T)`, `Θ` a form on the data of `Hom(V ⊕ V⁻, T)` with `Θ(f ⊠ c D f′) = conj θ(f′) · θ(f)`
on doubled data, and `δ`, `ε` rational isometries of `V` with `δ ε = −1`. The zero term of `Θ`
along the graph `{(δ y, y)}` at the doubled datum of `f′` and `f` is the matrix coefficient
`⟨f′, ω_{a,b}(ε, 1) f⟩`. -/
theorem zeroTerm_graphSplitting_doubledDatum (a b : normOneAutomorphicCharacters E)
    {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (V.hom T).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (V.hom T).rationalVectors ν θ)
    {Θ : W.spaceOfData (pairSigns s' (Sum.elim s (-s))) →L[ℂ] ℂ}
    {c : ℂ} (hc : ∀ f' f, Θ (W.doubledDatum hu c f' f) = conj (θ f') * θ f)
    {δ ε : unitaryGroupOf V.gram}
    (hδε : ((δ : GL n E) : Matrix n n E) * ((ε : GL n E) : Matrix n n E) = -1)
    (f' f : W.spaceOfData (pairSigns s' s)) :
    (V.graphSplitting (coe_star_mul_self_eq_neg_one hu) δ).isLagrangian_lagrangian.zeroTerm
        T W Θ (W.doubledDatum hu c f' f) =
      innerSL f' (W.pairWeilRep s s' a b h₄ h₇ (V.rationalEmbedding ε, 1) f) := by
  have hΘ := W.isLatticeInvariant_of_apply_doubledDatum hu V T hθ hc
  -- A right-invariant probability measure on `𝔸^{n′ × n} / E^{n′ × n}`.
  obtain ⟨μ, hμ₁, hμ₂⟩ : ∃ μ : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (standard E (n' × n)).rationalVectors.range), IsProbabilityMeasure μ ∧
        μ.IsAddRightInvariant :=
    ⟨Measure.addHaarMeasure ⊤, ⟨Measure.addHaarMeasure_self⟩, inferInstance⟩
  -- `⟨f′, ω(ε, 1) f⟩` is the mean of theta functions along the cover `B ↦ y(B)`.
  have hlift := hθ.innerSL_eq_integral_of_cover (W.isSelfDualLattice_rationalVectors _) μ
    (graphCover V T).continuous (graphCover_surjective V T) (graphCover_le V T) f'
    (W.pairWeilRep s s' a b h₄ h₇ (V.rationalEmbedding ε, 1) f)
  rw [← W.dataHeisenbergRep_eq (pairSigns s' s)] at hlift
  rw [Matrix.IsLagrangian.zeroTerm_eq_mixedValue_zero T W
      (V.graphSplitting (coe_star_mul_self_eq_neg_one hu) δ).isLagrangian_lagrangian hΘ
      (V.graphSplitting (coe_star_mul_self_eq_neg_one hu) δ) rfl μ,
    CompleteSplitting.mixedValue_zero_apply T W _ μ hΘ, hlift]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  obtain ⟨B, hB⟩ := (adelicUncurry E n' n).surjective (Quotient.out r)
  beta_reduce
  rw [← hB, W.kVec_graphSplitting hu hδε B, doubledDatum_apply, dataHeisenbergRep_boxProd,
    ContinuousAddEquiv.symm_apply_apply]
  dsimp only
  rw [map_smul, ← CoordChange.map_dataHeisenbergRep, ContinuousAddEquiv.apply_symm_apply,
    ← doubledDatum_apply, hc, mul_comm,
    ← W.apply_dataHeisenbergRep_pairWeilRep_of_mem_rationalPoints (a := a) (b := b) (h₄ := h₄)
      (h₇ := h₇) hθ.isLatticeInvariant (V.rationalEmbedding_mem_rationalPoints ε)
      (one_mem _)]
  rfl

/-- **The zero term along a graph at doubled Weil translates.** With `Θ`, `θ`, `c`, `δ`, `ε` as
in `TauCeti.WeilData.zeroTerm_graphSplitting_doubledDatum`, the zero term of `Θ` along the graph
`{(δ y, y)}` at the doubled datum of `ω_{a,b}(g′, 1) f′` and `ω_{a,b}(g, 1) f` is the matrix
coefficient `⟨f′, ω_{a,b}(g′⁻¹ ε g, 1) f⟩`. -/
theorem zeroTerm_graphSplitting_doubledDatum_pairWeilRep (a b : normOneAutomorphicCharacters E)
    {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (V.hom T).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (V.hom T).rationalVectors ν θ)
    {Θ : W.spaceOfData (pairSigns s' (Sum.elim s (-s))) →L[ℂ] ℂ}
    {c : ℂ} (hc : ∀ f' f, Θ (W.doubledDatum hu c f' f) = conj (θ f') * θ f)
    {δ ε : unitaryGroupOf V.gram}
    (hδε : ((δ : GL n E) : Matrix n n E) * ((ε : GL n E) : Matrix n n E) = -1)
    (f' f : W.spaceOfData (pairSigns s' s)) (g' g : adelicUnitaryGroup E s) :
    (V.graphSplitting (coe_star_mul_self_eq_neg_one hu) δ).isLagrangian_lagrangian.zeroTerm
        T W Θ (W.doubledDatum hu c (W.pairWeilRep s s' a b h₄ h₇ (g', 1) f')
          (W.pairWeilRep s s' a b h₄ h₇ (g, 1) f)) =
      innerSL f' (W.pairWeilRep s s' a b h₄ h₇ (g'⁻¹ * (V.rationalEmbedding ε * g), 1) f) := by
  have h : W.pairWeilRep s s' a b h₄ h₇ (V.rationalEmbedding ε, 1)
      (W.pairWeilRep s s' a b h₄ h₇ (g, 1) f) = W.pairWeilRep s s' a b h₄ h₇ (g', 1)
        (W.pairWeilRep s s' a b h₄ h₇ (g'⁻¹ * (V.rationalEmbedding ε * g), 1) f) := by
    rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk,
      Prod.mk_mul_mk, mul_inv_cancel_left, mul_one]
  rw [W.zeroTerm_graphSplitting_doubledDatum hu h₄ h₇ a b hθ hc hδε, h, innerSL_pairWeilRep]

end WeilData

end TauCeti
