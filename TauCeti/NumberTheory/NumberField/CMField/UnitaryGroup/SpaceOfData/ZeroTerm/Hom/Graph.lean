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

/-!
# Zero terms of doubled data along graphs

Let `E` be a CM field with Weil data `W`, `V = (J, x)` and `T = (J_T, x_T)` hermitian spaces with
adelic frames of signs `s` on `n` and `s′` on `n′`, and `u` a unit of `Ô` with `conj u · u = -1`,
so that `V ⊕ V⁻` has Gram matrix `diag(J, −J)` (`TauCeti.FramedHermitianSpace.neg`). Every
rational isometry `δ` of `V` gives a complete splitting of `V ⊕ V⁻` whose Lagrangian is the graph
`{(δ y, y)}` (`TauCeti.FramedHermitianSpace.graphSplitting`).

Let `θ` be a theta functional of `Hom(V, T)` and `Θ` a form on the data of `Hom(V ⊕ V⁻, T)`
invariant under its rational vectors with `Θ(f ⊠ c D f′) = conj θ(f′) · θ(f)` on doubled data
(`TauCeti.WeilData.doubledDatum`). The zero term of `Θ` along the graph of `δ` at the doubled datum
of `f′` and `f` is the matrix coefficient `⟨f′, ω_{a,b}(ε, 1) f⟩` at the rational point
`ε = −δ⁻¹`. It is the mean of `Θ(ϱ(k_H b) (f ⊠ c D f′))` over `b ∈ 𝔸^{n′ × n} / E^{n′ × n}`
(`Matrix.CompleteSplitting.mixedValue_zero_apply`). The vector `k_H b` has the parts `y ε` and `y`
on `V` and on `V⁻`, for `y = −x_T⁻¹ J_T⁻¹ b J x`, so the integrand is
`conj θ(ϱ(y) f′) · θ(ϱ(y) ω(ε, 1) f)`, and its mean along the cover `b ↦ y` of
`𝔸^{n′ × n} / Λ_{Hom(V, T)}` is `⟨f′, ω(ε, 1) f⟩`
(`TauCeti.ReproducingModel.IsThetaFunctional.innerSL_eq_integral_of_lift`).

## Main results

* `Matrix.unitaryGroupOf.exists_mul_eq_neg_one`: every `ε` has a `δ` with `δ ε = −1`.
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

namespace Matrix

/-- If `A B = 1`, then `A (B C) = C`. -/
theorem mul_mul_cancel_left_of_mul_eq_one {R : Type*} [Semiring R] {l m k : Type*} [Fintype l]
    [DecidableEq l] [Fintype m] {A : Matrix l m R} {B : Matrix m l R} (h : A * B = 1)
    (C : Matrix l k R) : A * (B * C) = C := by
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

end Matrix

namespace Matrix.unitaryGroupOf

variable {R : Type*} [Ring R] [StarRing R] {n : Type*} [Fintype n] [DecidableEq n]
  {A : Matrix n n R}

/-- For every element `ε` of the unitary group of a form, `δ = −ε⁻¹` lies in the unitary group and
satisfies `δ ε = −1`. -/
theorem exists_mul_eq_neg_one (ε : unitaryGroupOf A) :
    ∃ δ : unitaryGroupOf A, ((δ : GL n R) : Matrix n n R) * ((ε : GL n R) : Matrix n n R) = -1 := by
  refine ⟨⟨-(ε : GL n R)⁻¹, ?_⟩, ?_⟩
  · have h := (ε⁻¹).property
    rw [mem_unitaryGroupOf_iff] at h ⊢
    simpa [Units.val_neg] using h
  · simp [Units.val_neg]

end Matrix.unitaryGroupOf

namespace TauCeti

/-- Joining adelic `n′ × n₁` and `n′ × n₂` matrices, read as vectors, along
`(n′ × n₁) ⊕ (n′ × n₂) ≃ n′ × (n₁ ⊕ n₂)` gives the vector of the matrix with their columns side by
side. -/
theorem adelicSplitEquiv_adelicUncurry {E : Type} [Field E] [NumberField E]
    {n' n₁ n₂ : Type*}
    (A : Matrix n' n₁ (InfiniteAdeleRing E) × Matrix n' n₁ 𝔸ᶠ[E])
    (C : Matrix n' n₂ (InfiniteAdeleRing E) × Matrix n' n₂ 𝔸ᶠ[E]) :
    adelicSplitEquiv E ((Equiv.prodSumDistrib n' n₁ n₂).symm.trans
        ((Equiv.refl n').prodCongr (Equiv.refl (n₁ ⊕ n₂))))
        (adelicUncurry E n' n₁ A, adelicUncurry E n' n₂ C) =
      adelicUncurry E n' (n₁ ⊕ n₂) (fromCols A.1 C.1, fromCols A.2 C.2) := by
  ext q <;> obtain ⟨i, j | j⟩ := q <;> simp [adelicUncurry_apply, Matrix.vec]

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

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} [DecidableEq (InfinitePlace E)]
  {u : (FiniteAdeleRing.integralAdeles (𝓞 E) E)ˣ} (hu : star u * u = -1)
  {V : FramedHermitianSpace E s} {T : FramedHermitianSpace E s'}

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- **The zero term along a graph at a doubled datum.** Let `θ` be a theta functional of
`Hom(V, T)`, `Θ` a form on the data of `Hom(V ⊕ V⁻, T)` invariant under its rational vectors with
`Θ(f ⊠ c D f′) = conj θ(f′) · θ(f)` on doubled data, and `δ`, `ε` rational isometries of `V` with
`δ ε = −1`. The zero term of `Θ` along the graph `{(δ y, y)}` at the doubled datum of `f′` and `f`
is the matrix coefficient `⟨f′, ω_{a,b}(ε, 1) f⟩`. -/
theorem zeroTerm_graphSplitting_doubledDatum (a b : normOneAutomorphicCharacters E)
    {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (V.hom T).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (V.hom T).rationalVectors ν θ)
    {Θ : W.spaceOfData (pairSigns s' (Sum.elim s (-s))) →L[ℂ] ℂ}
    (hΘ : IsLatticeInvariant
      ((V.sum (V.neg (coe_star_mul_self_eq_neg_one hu))).hom T).rationalVectors Θ)
    {c : ℂ} (hc : ∀ f' f, Θ (W.doubledDatum hu c f' f) = conj (θ f') * θ f)
    {δ ε : unitaryGroupOf V.gram}
    (hδε : ((δ : GL n E) : Matrix n n E) * ((ε : GL n E) : Matrix n n E) = -1)
    (f' f : W.spaceOfData (pairSigns s' s)) :
    (V.graphSplitting (coe_star_mul_self_eq_neg_one hu) δ).isLagrangian_lagrangian.zeroTerm
        T W Θ (W.doubledDatum hu c f' f) =
      innerSL f' (W.pairWeilRep s s' a b h₄ h₇ (V.rationalEmbedding ε, 1) f) := by
  -- A right-invariant probability measure on `𝔸^{n′ × n} / E^{n′ × n}`.
  obtain ⟨μ, hμ₁, hμ₂⟩ : ∃ μ : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (standard E (n' × n)).rationalVectors.range), IsProbabilityMeasure μ ∧
        μ.IsAddRightInvariant :=
    ⟨Measure.addHaarMeasure ⊤, ⟨Measure.addHaarMeasure_self⟩, inferInstance⟩
  -- `J_T J_T⁻¹ = 1`, `J_T⁻¹ J_T = 1` and `J⁻¹ J = 1` over any ring receiving `E`.
  have hJT {R : Type} [CommRing R] (φ : E →+* R) : T.gram.map φ * T.gram⁻¹.map φ = 1 :=
    GeneralLinearGroup.coe_map_mul_map_inv φ T.isUnit_gram.unit
  have hJT' {R : Type} [CommRing R] (φ : E →+* R) : T.gram⁻¹.map φ * T.gram.map φ = 1 :=
    GeneralLinearGroup.coe_map_inv_mul_map φ T.isUnit_gram.unit
  have hJV' {R : Type} [CommRing R] (φ : E →+* R) : V.gram⁻¹.map φ * V.gram.map φ = 1 :=
    GeneralLinearGroup.coe_map_inv_mul_map φ V.isUnit_gram.unit
  -- The cover `y(B) = −x_T⁻¹ J_T⁻¹ B J x` of `𝔸^{n′ × n} / Λ_{Hom(V, T)}`.
  obtain ⟨y, hy⟩ : ∃ y : ((n' × n → E∞) × (n' × n → 𝔸ᶠ[E])) →ₜ+
      ((n' × n → E∞) × (n' × n → 𝔸ᶠ[E])), ∀ B, y (adelicUncurry E n' n B) =
        adelicUncurry E n' n
          (-(((T.frame.1⁻¹ : GL n' E∞) : Matrix n' n' E∞) * T.gram⁻¹.map (algebraMap E E∞)) * B.1 *
              (V.gram.map (algebraMap E E∞) * (V.frame.1 : Matrix n n E∞)),
            -(((T.frame.2⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) *
                T.gram⁻¹.map (algebraMap E 𝔸ᶠ[E])) * B.2 *
              (V.gram.map (algebraMap E 𝔸ᶠ[E]) * (V.frame.2 : Matrix n n 𝔸ᶠ[E]))) :=
    ⟨Prod.adelicMulVec
      ((-(((T.frame.1⁻¹ : GL n' E∞) : Matrix n' n' E∞) * T.gram⁻¹.map (algebraMap E E∞))) ⊗ₖ
          (V.gram.map (algebraMap E E∞) * (V.frame.1 : Matrix n n E∞))ᵀ,
        (-(((T.frame.2⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) *
            T.gram⁻¹.map (algebraMap E 𝔸ᶠ[E]))) ⊗ₖ
          (V.gram.map (algebraMap E 𝔸ᶠ[E]) * (V.frame.2 : Matrix n n 𝔸ᶠ[E]))ᵀ),
      fun B ↦ by rw [adelicMulVec_kronecker_adelicUncurry, transpose_transpose,
        transpose_transpose]⟩
  -- `y` carries the rational vectors `E^{n′ × n}` to those of `Hom(V, T)`.
  have hle : (standard E (n' × n)).rationalVectors.range ≤
      (V.hom T).rationalVectors.range.comap (y : _ →+ _) := by
    rintro _ ⟨γ, rfl⟩
    have hγ : (standard E (n' × n)).rationalVectors γ = adelicUncurry E n' n
        ((of fun i j ↦ γ (i, j)).map (algebraMap E _),
          (of fun i j ↦ γ (i, j)).map (algebraMap E _)) := by
      rw [rationalVectors_standard, adelicUncurry_map]
      -- `of fun i j ↦ γ (i, j)` is `γ` read as a matrix, so both sides are the same vector.
      rfl
    have h := mulVec_inv_frame_hom_mul_map_kronecker V T (-T.gram⁻¹) V.gram
      ((of fun i j ↦ γ (i, j)).map (algebraMap E _), (of fun i j ↦ γ (i, j)).map (algebraMap E _))
    simp only [← hγ, rationalVectors_standard, ← mulVec_mulVec, ← coe_units_inv] at h
    have hmv {R : Type} [CommRing R] [Algebra E R] :
        algebraMap E R ∘ (((-T.gram⁻¹) ⊗ₖ V.gramᵀ) *ᵥ γ) =
          ((-T.gram⁻¹) ⊗ₖ V.gramᵀ).map (algebraMap E R) *ᵥ (algebraMap E R ∘ γ) :=
      funext fun i ↦ RingHom.map_mulVec _ _ _ i
    rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range]
    refine ⟨((-T.gram⁻¹) ⊗ₖ V.gramᵀ) *ᵥ γ, ?_⟩
    rw [AddMonoidHom.coe_ofClass, hγ, hy, rationalVectors_apply, hmv, hmv, h]
    refine congrArg _ (Prod.ext ?_ ?_)
    · simp only [Matrix.map_neg _ (map_neg (algebraMap E E∞)), Matrix.mul_neg]
    · simp only [Matrix.map_neg _ (map_neg (algebraMap E 𝔸ᶠ[E])), Matrix.mul_neg]
  -- `y` is onto.
  have hsurj : Function.Surjective fun w ↦
      (y w : ((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
        (V.hom T).rationalVectors.range) := by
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
    rw [hy]
    congr 2
    refine Prod.ext ?_ ?_ <;>
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc,
      mul_mul_cancel_left_of_mul_eq_one (hJT' (algebraMap E (InfiniteAdeleRing E))),
      mul_mul_cancel_left_of_mul_eq_one (hJT' (algebraMap E 𝔸ᶠ[E])),
      mul_mul_cancel_left_of_mul_eq_one (hJV' (algebraMap E (InfiniteAdeleRing E))),
      mul_mul_cancel_left_of_mul_eq_one (hJV' (algebraMap E 𝔸ᶠ[E])),
      mul_mul_cancel_left_of_mul_eq_one (Units.inv_mul T.frame.1),
      mul_mul_cancel_left_of_mul_eq_one (Units.inv_mul T.frame.2), Units.inv_mul, Matrix.mul_one]
  let p := QuotientAddGroup.map _ _ _ hle
  have hp : Continuous p := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2
    (QuotientAddGroup.continuous_mk.comp y.continuous)
  have hp_surj : Function.Surjective p :=
    QuotientAddGroup.map_surjective_of_surjective _ _ _ hsurj hle
  have hlift := hθ.innerSL_eq_integral_of_lift (W.isSelfDualLattice_rationalVectors _) μ hp
    hp_surj (y := fun q ↦ y (Quotient.out q))
    (fun q ↦ (QuotientAddGroup.map_mk _ _ _ hle (Quotient.out q)).symm.trans
      (congrArg p (QuotientAddGroup.out_eq' q)))
    f' (W.pairWeilRep s s' a b h₄ h₇ (V.rationalEmbedding ε, 1) f)
  rw [← W.dataHeisenbergRep_eq (pairSigns s' s)] at hlift
  -- The frame of the induced splitting of `Hom(V ⊕ V⁻, T)`: at `B` its vector has the parts
  -- `y(B) ε` on `V` and `y(B)` on `V⁻`, the latter read through `x ↦ (x_∞, u⁻¹ x_f)`.
  have hk (B : Matrix n' n (InfiniteAdeleRing E) × Matrix n' n 𝔸ᶠ[E]) :
      (((V.graphSplitting (coe_star_mul_self_eq_neg_one hu) δ).copy rfl
          gram_standard).homSource T).kVec (adelicUncurry E n' n B) =
        adelicSplitEquiv E ((Equiv.prodSumDistrib n' n n).symm.trans
            ((Equiv.refl n').prodCongr (Equiv.refl (n ⊕ n))))
          ((adelicUnitaryGroup.onHom E s s' (V.rationalEmbedding ε, 1))⁻¹ •
              y (adelicUncurry E n' n B),
            (W.negSource hu (pairSigns_neg_right s' s)).equiv.symm
              (y (adelicUncurry E n' n B))) := by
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
    have hδJ : (((δ : GL n E) : Matrix n n E))ᴴ * V.gram =
        -(V.gram * ((ε : GL n E) : Matrix n n E)) := by
      have h := mem_unitaryGroupOf_iff.1 δ.property
      rw [star_eq_conjTranspose] at h
      calc (((δ : GL n E) : Matrix n n E))ᴴ * V.gram
          = -((((δ : GL n E) : Matrix n n E))ᴴ * V.gram *
              (((δ : GL n E) : Matrix n n E) * ((ε : GL n E) : Matrix n n E))) := by
            rw [hδε, Matrix.mul_neg, Matrix.mul_one, neg_neg]
        _ = -(V.gram * ((ε : GL n E) : Matrix n n E)) := by rw [← Matrix.mul_assoc, h]
    rw [hy, negSource_equiv_symm_apply, ← map_inv, Prod.inv_mk, inv_one,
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
  rw [Matrix.IsLagrangian.zeroTerm_eq_mixedValue_zero T W
      (V.graphSplitting (coe_star_mul_self_eq_neg_one hu) δ).isLagrangian_lagrangian hΘ
      (V.graphSplitting (coe_star_mul_self_eq_neg_one hu) δ) rfl μ,
    CompleteSplitting.mixedValue_zero_apply T W _ μ hΘ, hlift]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  obtain ⟨B, hB⟩ := (adelicUncurry E n' n).surjective (Quotient.out r)
  beta_reduce
  rw [← hB, hk B, doubledDatum_apply, dataHeisenbergRep_boxProd,
    ContinuousAddEquiv.symm_apply_apply]
  dsimp only
  rw [map_smul, ← CoordChange.map_dataHeisenbergRep, ContinuousAddEquiv.apply_symm_apply,
    ← doubledDatum_apply, hc, mul_comm,
    ← W.apply_dataHeisenbergRep_pairWeilRep_of_mem_rationalPoints (a := a) (b := b) (h₄ := h₄)
      (h₇ := h₇) hθ.isLatticeInvariant (V.rationalEmbedding_mem_rationalPoints ε)
      (one_mem _)]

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
    (hΘ : IsLatticeInvariant
      ((V.sum (V.neg (coe_star_mul_self_eq_neg_one hu))).hom T).rationalVectors Θ)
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
  rw [W.zeroTerm_graphSplitting_doubledDatum hu h₄ h₇ a b hθ hΘ hc hδε, h, innerSL_pairWeilRep]

end WeilData

end TauCeti
