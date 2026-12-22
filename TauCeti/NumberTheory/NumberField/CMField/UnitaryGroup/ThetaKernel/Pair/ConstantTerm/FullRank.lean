/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.ConstantTerm
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.MapLeftInverse
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.CentralPhase
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RankOneMap
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.SupportCondition

/-!
# Terms of the constant term on local data of full rank

Let `E` be a CM field with Weil data `W`, and let `π : 𝔸_f → F` read a set `A` of finite places
disjoint from its conjugate. The local datum `v ⊗ (Ψ ∘ π)·vac` of a Fock vector `v` and a locally
constant function `Ψ` on the `b × n` matrices over `F` (`TauCeti.WeilData.localDatum`) is killed by
every linear map `ℓ` that is invariant under the Heisenberg translations by the adelic matrices
`X ξ Z`, for a fixed `X ∈ GL_b(𝔸)` and a fixed nonzero rational `b × p` matrix `ξ`, as soon as `Ψ`
lives on matrices `w` of full rank (`L wᵀ = 1` for some `L`): such a `w` pairs nontrivially with
the column space of `X ξ`.

The terms `CT_ξ(f)` of the constant term of the theta kernel along an isotropic splitting
(`TauCeti.IsotropicSplitting.radicalThetaTerm`) have this form. For each rational `ξ`, `CT_ξ(f)` is
the value at the matrix slice `f[x_T⁻¹ ξ]` of a bounded form invariant under the translations by
`x_T⁻¹ ξ Z`: the mean of the Heisenberg translates of `θ₀` along the radical. So `CT_ξ(f) = 0` for
`ξ ≠ 0` whenever that slice is, up to a scalar and a Weil translate, a local datum of full rank.
This removes every term but the zero term from the constant term of the theta integral of the
standard column data of a split tame character.

## Main results

* `TauCeti.WeilData.apply_localDatum_eq_zero_of_mul_map_mul_invariant`: a linear map invariant
  under the translations by `X ξ Z` kills the local data of full rank.
* `TauCeti.WeilData.apply_pairWeilRep_localDatum_eq_zero_of_mul_map_mul_invariant`: the same for
  the Weil translates `ω_{a,c}(q)(v ⊗ (Ψ ∘ π)·vac)`.
* `TauCeti.IsotropicSplitting.exists_radicalThetaTerm_eq_apply_homSlice`: `CT_ξ(f) = ℓ(f[x_T⁻¹ ξ])`
  for a bounded form `ℓ` invariant under the translations by `x_T⁻¹ ξ Z`.
* `TauCeti.IsotropicSplitting.radicalThetaTerm_eq_zero_of_homSlice_eq_smul`: `CT_ξ(f) = 0` for
  `ξ ≠ 0` when the slice `f[x_T⁻¹ ξ]` is a multiple of a Weil translate of a local datum of full
  rank.

## Attribution

Adapted from `New.Exchange.theta_zeroTerm_stdColDatum_eq_zero` and
`New.Exchange.constTermAt_replicateCol_eq_zero_of_ne_zero` in
`src/New/Determinant/Exchange/RemovingPlanes.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the splitting is along one line and the
function is the standard column datum of a split tame character; the vanishing is shown for the
zero term along a splitting of the target space through each nonzero isotropic vector, which needs
the existence of such splittings. Here `Ψ` is any function of full rank, the splitting is along any
number of lines, and the term of `ξ` is written directly as a form on the slice at `ξ`, so no
splitting of the target space is used.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {F : Type*} [Ring F] [Nontrivial F]
  [TopologicalSpace F] {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}
  {Φ : CMType E} (W : WeilData Φ) {b n p : Type*} [Fintype b] [DecidableEq b] [Fintype n]
  [DecidableEq n] [Fintype p] [DecidableEq (InfinitePlace E)]
  {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **Invariant maps kill local data of full rank.** Let `X ∈ GL_b(𝔸)`, let `ξ ≠ 0` be a rational
`b × p` matrix, and let `ℓ` be a linear map on the space of data of signs `s` on `b × n`, invariant
under the Heisenberg translations by the adelic `b × n` matrices `X ξ Z`. If `Ψ` vanishes off the
matrices `w` over `F` with `L wᵀ = 1` for some `L`, then `ℓ` kills the local datum
`v ⊗ (Ψ ∘ π)·vac`. -/
theorem apply_localDatum_eq_zero_of_mul_map_mul_invariant {s : b × n → ℤˣ}
    (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (h : ReadsAt O A π)
    (X : GL b (InfiniteAdeleRing E) × GL b 𝔸ᶠ[E]) {ξ : Matrix b p E} (hξ : ξ ≠ 0)
    {ℓ : W.spaceOfData s →ₗ[ℂ] M}
    (hℓ : ∀ (Z : Matrix p n (InfiniteAdeleRing E) × Matrix p n 𝔸ᶠ[E]) f,
      ℓ (W.dataHeisenbergRep s (adelicUncurry E b n
        ((X.1 : Matrix b b _) * ξ.map (algebraMap E _) * Z.1,
          (X.2 : Matrix b b _) * ξ.map (algebraMap E _) * Z.2)) f) = ℓ f)
    {Ψ : LocallyConstant.compactlySupported ℂ (b × n → F) ℂ}
    (hΨ : ∀ w, Ψ.val w ≠ 0 → ∃ L : Matrix b n F, L * (of (Function.curry w))ᵀ = 1)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    ℓ (W.localDatum s hc h Ψ v) = 0 := by
  classical
  -- The adelic matrix `X ξ`, with entries in the ring `𝔸[E]` of pairs.
  let Y : Matrix b p 𝔸[E] := of fun i j ↦
    (((X.1 : Matrix b b (InfiniteAdeleRing E)) * ξ.map (algebraMap E (InfiniteAdeleRing E)) :
        Matrix b p (InfiniteAdeleRing E)) i j,
      ((X.2 : Matrix b b 𝔸ᶠ[E]) * ξ.map (algebraMap E 𝔸ᶠ[E]) : Matrix b p 𝔸ᶠ[E]) i j)
  rw [localDatum_def, realIntegrated_schrodingerOp]
  refine W.map_schrodingerOp_eq_zero_of_mul_mul_invariant hc
    (h.isSchwartzBruhatAbove_comp Ψ.val.isLocallyConstant
      (LocallyConstant.mem_compactlySupported.1 Ψ.property)) Y (1 : Matrix n n 𝔸[E])
    (fun z f ↦ ?_) (fun y hy ↦ ?_) _
  · have hvec : ((adelicVectorEquiv (𝓞 E) E (b × n)).symm fun x ↦
          (Y * z * (1 : Matrix n n 𝔸[E])) x.1 x.2) =
        adelicUncurry E b n
          ((X.1 : Matrix b b _) * ξ.map (algebraMap E _) * z.map Prod.fst,
            (X.2 : Matrix b b _) * ξ.map (algebraMap E _) * z.map Prod.snd) := by
      rw [Matrix.mul_one]
      refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
        simp [Y, Matrix.mul_apply, vec, mul_comm]
    rw [hvec]
    exact hℓ (z.map Prod.fst, z.map Prod.snd) f
  · -- A nonzero column of `ξ` pairs nontrivially with a matrix of full rank.
    obtain ⟨i, j, hij⟩ : ∃ i j, ξ i j ≠ 0 := by
      by_contra! h0
      exact hξ (Matrix.ext h0)
    obtain ⟨L, hL⟩ := hΨ _ hy
    have h_col := π.conjTranspose_mul_mul_ne_zero_of_transpose X.2 (d := fun i ↦ ξ i j)
      (Function.ne_iff.2 ⟨i, hij⟩) (U := of (Function.curry y)) 1 ⟨L, hL⟩
    refine fun h0 ↦ h_col (Matrix.ext fun u k ↦ ?_)
    simpa [Y, Matrix.mul_apply, mulVec, dotProduct] using congrFun (congrFun h0 j) k

variable (a c : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- **Invariant maps kill Weil translates of local data of full rank.** Under the hypotheses of
`TauCeti.WeilData.apply_localDatum_eq_zero_of_mul_map_mul_invariant` for the signs of the pair of
`s` on `n` and `u` on `b`, `ℓ` also kills `ω_{a,c}(q)(v ⊗ (Ψ ∘ π)·vac)` for every point `q` of
`G(s) × G(u)`. -/
theorem apply_pairWeilRep_localDatum_eq_zero_of_mul_map_mul_invariant {s : n → ℤˣ} {u : b → ℤˣ}
    (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (h : ReadsAt O A π)
    (X : GL b (InfiniteAdeleRing E) × GL b 𝔸ᶠ[E]) {ξ : Matrix b p E} (hξ : ξ ≠ 0)
    {ℓ : W.spaceOfData (pairSigns u s) →ₗ[ℂ] M}
    (hℓ : ∀ (Z : Matrix p n (InfiniteAdeleRing E) × Matrix p n 𝔸ᶠ[E]) f,
      ℓ (W.dataHeisenbergRep (pairSigns u s) (adelicUncurry E b n
        ((X.1 : Matrix b b _) * ξ.map (algebraMap E _) * Z.1,
          (X.2 : Matrix b b _) * ξ.map (algebraMap E _) * Z.2)) f) = ℓ f)
    {Ψ : LocallyConstant.compactlySupported ℂ (b × n → F) ℂ}
    (hΨ : ∀ w, Ψ.val w ≠ 0 → ∃ L : Matrix b n F, L * (of (Function.curry w))ᵀ = 1)
    (q : adelicUnitaryGroup E s × adelicUnitaryGroup E u)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns u s))) :
    ℓ (W.pairWeilRep s u a c h₄ h₇ q (W.localDatum (pairSigns u s) hc h Ψ v)) = 0 := by
  -- `ℓ ∘ ω(q)` is invariant along `q₂⁻¹ X ξ`.
  refine W.apply_localDatum_eq_zero_of_mul_map_mul_invariant hc h
    ((q.2 : GL b (InfiniteAdeleRing E) × GL b 𝔸ᶠ[E])⁻¹ * X) hξ
    (ℓ := ℓ ∘ₗ (W.pairWeilRep s u a c h₄ h₇ q :
      W.spaceOfData (pairSigns u s) →ₗ[ℂ] W.spaceOfData (pairSigns u s))) (fun Z f ↦ ?_) hΨ v
  have h_inv := hℓ (Z.1 * (((q.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1⁻¹ : GL n _) :
      Matrix n n _), Z.2 * (((q.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2⁻¹ : GL n _) :
      Matrix n n _)) (W.pairWeilRep s u a c h₄ h₇ q f)
  simp only [LinearMap.comp_apply]
  rw [pairWeilRep_dataHeisenbergRep_adelicUncurry, ← h_inv]
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, Units.val_mul,
    ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

end WeilData

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace GlobalNumberFields

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n₀ n' p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n']
  [DecidableEq n'] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ}
  {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) (T : FramedHermitianSpace E s')
  (μ : MeasureTheory.Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range)) [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (a c : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : MeasureTheory.Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [MeasureTheory.IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

include hθ hθ₀ in
/-- **The term of `ξ` is a form on the slice at `ξ`.** For every rational `n′ × p` matrix `ξ` there
is a bounded form `ℓ` on the space of data of `Hom(V₀, T)` with `CT_ξ(f) = ℓ(f[X])` for every `f`,
where `X = x_T⁻¹ ξ`, and `ℓ` is invariant under the Heisenberg translations by the adelic
`n′ × n₀` matrices `X Z`. The hypotheses on `θ`, `θ₀` and `μ` are those of
`TauCeti.IsotropicSplitting.thetaTerm_adelicUnipotent_zero`. -/
theorem exists_radicalThetaTerm_eq_apply_homSlice (ξ : Matrix n' p E) :
    ∃ ℓ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ,
      (∀ f, D.radicalThetaTerm T W μ θ θ₀ a c h₄ h₇ ξ f = ℓ (D.homSlice T W μ θ θ₀
        (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
          ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) f)) ∧
      ∀ (Z : Matrix p n₀ (InfiniteAdeleRing E) × Matrix p n₀ 𝔸ᶠ[E]) f,
        ℓ (W.dataHeisenbergRep (pairSigns s' s₀) (adelicUncurry E n' n₀
          (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _) * Z.1,
            ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _) * Z.2)) f) =
          ℓ f := by
  by_cases hξ : ξᴴ * T.gram * ξ = 0
  swap
  · exact ⟨0, fun f ↦ by simp [hξ], fun _ _ ↦ by simp⟩
  set X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E] :=
    (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
      ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) with hX
  -- `ξ` is isotropic in the frame coordinates of `T`.
  obtain ⟨hG₁, hG₂⟩ := T.pairing_rationalFrameCoords_eq_zero hξ
  have hX₁ : X.1ᴴ * diagonal (fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)) * X.1 = 0 := by
    simpa only [hX, rationalFrameCoords_fst, coe_units_inv] using hG₁
  have hX₂ : X.2ᴴ * X.2 = 0 := by
    simpa only [hX, rationalFrameCoords_snd, coe_units_inv] using hG₂
  -- The adelic `p × n₀` matrices `(x₀⁻¹ c)* ε₀` of the radical, for `c ∈ M_{n₀ × p}(𝔸)`.
  let R (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) :
      Matrix p n₀ (InfiniteAdeleRing E) × Matrix p n₀ 𝔸ᶠ[E] :=
    ((((V₀.frame.1⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.1)ᴴ *
        diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)),
      (((V₀.frame.2⁻¹ : GL n₀ _) : Matrix n₀ n₀ _) * c.2)ᴴ)
  -- The translations `X (x₀⁻¹ c)* ε₀`, an isotropic image.
  let φ : (Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) →ₜ+
      ((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) :=
    { toFun c := adelicUncurry E n' n₀ (X.1 * (R c).1, X.2 * (R c).2)
      map_zero' := by simp [R, vec_zero]
      map_add' c d := by
        rw [← map_add]
        congr 1
        refine Prod.ext ?_ ?_ <;> simp only [R, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk,
          Matrix.mul_add, conjTranspose_add, Matrix.add_mul]
      continuous_toFun := by
        have hR : Continuous R := by fun_prop
        simp only [adelicUncurry_apply]
        refine .prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_) <;>
          simp only [vec, transpose_apply] <;>
          exact Continuous.matrix_elem (by fun_prop) _ _ }
  have hφ (c d) : adelicHeisenbergDatum (n' × n₀) (W.j / 2) W.half_j_mem_skewAdjoint
      (pairSigns s' s₀) (φ c) (φ d) = 1 :=
    adelicHeisenbergDatum_adelicUncurry_mul_eq_one (s₀ := s₀) (W.j / 2) W.half_j_mem_skewAdjoint
      hX₁ hX₂ (R c) (R d)
  -- Rational `c` give rational vectors of `Hom(V₀, T)`, under which `θ₀` is invariant.
  have hinv : ∀ γ ∈ principalMatrixProdSubgroup E n₀ p, ∀ f,
      θ₀ (W.dataHeisenbergRep (pairSigns s' s₀) (φ γ) f) = θ₀ f := by
    intro γ hγ f
    obtain ⟨q, rfl⟩ := (mem_principalMatrixProdSubgroup E).1 hγ
    have hrat : φ (q.map (algebraMap E _), q.map (algebraMap E _)) =
        (V₀.hom T).rationalVectors (vec (ξ * qᴴ * V₀.gram)ᵀ) :=
      (V₀.rationalVectors_hom_vec_mul_conjTranspose_mul_gram T ξ q).symm
    rw [hrat, dataHeisenbergRep_eq]
    exact hθ₀.isLatticeInvariant.apply_heisenbergRep _ _
  let _ : MeasurableSpace ((Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) ⧸
    principalMatrixProdSubgroup E n₀ p) := borel _
  have : BorelSpace ((Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) ⧸
    principalMatrixProdSubgroup E n₀ p) := ⟨rfl⟩
  let ν := MeasureTheory.Measure.addHaarMeasure
    (⊤ : TopologicalSpace.PositiveCompacts ((Matrix n₀ p (InfiniteAdeleRing E) ×
      Matrix n₀ p 𝔸ᶠ[E]) ⧸ principalMatrixProdSubgroup E n₀ p))
  refine ⟨(W.dataHeisenbergRep (pairSigns s' s₀)).isotropicMean ν hφ hinv, fun f ↦ ?_,
    fun Z f ↦ ?_⟩
  · rw [D.radicalThetaTerm_of_isotropic T W μ θ θ₀ a c h₄ h₇ hξ,
      AddSubgroup.quotientMean_eq_integral_out _ ν,
      HeisenbergDatum.Representation.isotropicMean_apply]
    simp only [D.thetaTerm_adelicUnipotent_zero T W μ a c h₄ h₇ hθ hθ₀]
    -- The two integrands are the same once the local definitions `φ` and `R` are unfolded.
    rfl
  · -- Every adelic `Z` is `R c` for `c = (x₀ (Z ε₀)*, x₀ Z*)`, as `ε₀² = 1`.
    have hZ : R ((V₀.frame.1 : Matrix n₀ n₀ _) *
          (Z.1 * diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)))ᴴ,
        (V₀.frame.2 : Matrix n₀ n₀ _) * Z.2ᴴ) = Z := by
      refine Prod.ext ?_ ?_
      · simp only [R, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
          conjTranspose_conjTranspose]
        rw [Matrix.mul_assoc, diagonal_intCast_units_mul_self, Matrix.mul_one]
      · simp only [R, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
          conjTranspose_conjTranspose]
    conv_lhs => rw [← hZ]
    exact (W.dataHeisenbergRep (pairSigns s' s₀)).isotropicMean_apply_map ν hφ hinv _ f

variable {F : Type*} [Ring F] [Nontrivial F] [TopologicalSpace F] {O : Subring F}
  {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F} [DecidableEq (InfinitePlace E)]
  (a' c' : normOneAutomorphicCharacters E)

include hθ hθ₀ in
/-- **Terms of local data of full rank.** Let `ξ ≠ 0` be a rational `n′ × p` matrix, and suppose
that the slice `f[x_T⁻¹ ξ]` is `r • ω_{a′,c′}(q)(v ⊗ (Ψ ∘ π)·vac)` for a function `Ψ` that
vanishes off the matrices `w` over `F` with `L wᵀ = 1` for some `L`. Then the term `CT_ξ(f)` of the
constant term along `D` is `0`. The hypotheses on `θ`, `θ₀` and `μ` are those of
`TauCeti.IsotropicSplitting.thetaTerm_adelicUnipotent_zero`. -/
theorem radicalThetaTerm_eq_zero_of_homSlice_eq_smul
    (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (h : ReadsAt O A π)
    {ξ : Matrix n' p E} (hξ : ξ ≠ 0) {f : W.spaceOfData (pairSigns s' s)} {r : ℂ}
    {q : adelicUnitaryGroup E s₀ × adelicUnitaryGroup E s'}
    {Ψ : LocallyConstant.compactlySupported ℂ (n' × n₀ → F) ℂ}
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s₀))}
    (hf : D.homSlice T W μ θ θ₀
        (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
          ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) f =
      r • W.pairWeilRep s₀ s' a' c' h₄ h₇ q (W.localDatum (pairSigns s' s₀) hc h Ψ v))
    (hΨ : ∀ w, Ψ.val w ≠ 0 → ∃ L : Matrix n' n₀ F, L * (of (Function.curry w))ᵀ = 1) :
    D.radicalThetaTerm T W μ θ θ₀ a c h₄ h₇ ξ f = 0 := by
  obtain ⟨ℓ, hℓ, h_inv⟩ := D.exists_radicalThetaTerm_eq_apply_homSlice W T μ a c h₄ h₇ hθ hθ₀ ξ
  have h0 := W.apply_pairWeilRep_localDatum_eq_zero_of_mul_map_mul_invariant a' c' h₄ h₇ hc h
    T.frame⁻¹ hξ (ℓ := (ℓ : W.spaceOfData (pairSigns s' s₀) →ₗ[ℂ] ℂ)) h_inv hΨ q v
  rw [ContinuousLinearMap.coe_coe] at h0
  rw [hℓ, hf, map_smul, h0, smul_zero]

end IsotropicSplitting

end TauCeti

