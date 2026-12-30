/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Basic
import TauCeti.Geometry.Symplectic.Complex.Module.Basic
import TauCeti.NumberTheory.NumberField.CMType.RealTensor

/-!
# Period maps for a CM type

Let `Φ` be a CM type on a commutative ring `E`, `φ₀ ∈ Φ` a base embedding and `n` a finite index
set. Everything here is built on the complex space `Φ → n → ℂ`. When `E` is a CM field, `Φ` holds
one embedding above each infinite place, and `Φ → n → ℂ` is the real vector space `(E ⊗ ℝ)ⁿ`
written in the coordinates `ℂ^Φ` of `E ⊗ ℝ`, taken `n` times. For a matrix `J ∈ Mₙ(ℂ)`, the
*period structure* `𝒥` acts on `Φ → n → ℂ` as `i·J` in the coordinate `φ₀` and as multiplication
by `i` in every other coordinate. A *period map for `J`* is a real-linear isomorphism
`Q : (Φ → n → ℂ) ≃ₗ[ℝ] V` onto a complex vector space `V` whose real scalar action is the
restriction of its complex one, carrying `𝒥` to multiplication by `i`.

`𝒥` squares to `-1` exactly when `J² = 1`; so a period map for `J` exists exactly when `J² = 1`,
the space `V = Φ → n → ℂ` with the complex structure `𝒥` giving one. Transported through period
maps, a real-linear map between the coordinate spaces is complex-linear exactly when it intertwines
the period structures. Scalars `c ∈ E`, acting by `φ(c)` in the coordinate `φ`, commute with the
period structure, so multiplication by `c` carried through a period map is a complex-linear
endomorphism of `V`, and a ring homomorphism in `c`. The dimension of `V` is computed in
`TauCeti.NumberTheory.NumberField.CMType.Finrank`: for such a `V` it needs only the real-linear
isomorphism `Q`, not the period-map equation.

## Main definitions

* `TauCeti.CMType.vecEmbedding Φ`: the diagonal map `Eⁿ → Φ → n → ℂ`.
* `TauCeti.CMType.matrixAction Φ z`: the action of `z ∈ Mₙ(E)` on `Φ → n → ℂ`.
* `TauCeti.CMType.periodStructure Φ φ₀ J`: the complex-linear endomorphism `𝒥` of `Φ → n → ℂ`.
* `TauCeti.CMType.IsPeriodMap Φ φ₀ J Q`: `Q ∘ 𝒥 = i • Q`.
* `TauCeti.CMType.IsPeriodMap.scalarAction`: multiplication by `c ∈ E` on `V`, through a period
  map.

## Main results

* `TauCeti.CMType.vecEmbedding_injective`, `TauCeti.CMType.span_range_vecEmbedding`: for a field
  `E` with a complex embedding the diagonal map is injective, and for a finite reduced
  `ℚ`-algebra `E` the image of `Eⁿ` spans `Φ → n → ℂ` over `ℝ`.
* `TauCeti.CMType.matrixAction_mul`, `TauCeti.CMType.matrixAction_vecEmbedding`: the action of
  `Mₙ(E)` is multiplicative and extends its action on `Eⁿ`.
* `TauCeti.CMType.matrixAction_periodStructure`: `z ∈ GL_n(E)` carries the period structure of
  `J` to that of `φ₀(z) J φ₀(z)⁻¹`.
* `TauCeti.CMType.matrixAction_scalar_periodStructure`: scalar matrices commute with the period
  structure.
* `TauCeti.CMType.periodStructure_comp_self_eq_neg_id_iff`: `𝒥 ∘ 𝒥 = -1 ↔ J * J = 1`.
* `TauCeti.CMType.periodStructure_injective`: the period structure determines `J`.
* `TauCeti.CMType.IsPeriodMap.mul_self_eq_one`: a period map for `J` exists only if `J * J = 1`.
* `TauCeti.CMType.exists_isPeriodMap`: for `J * J = 1` a period map for `J` exists.
* `TauCeti.CMType.IsPeriodMap.exists_restrictScalars_eq_iff`: for period maps `Q`, `Q'`, the map
  `Q' ∘ F ∘ Q⁻¹` is complex-linear exactly when `F` intertwines the period structures.

## References

* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, file `Lib/Shimura/Uniformisation/AdelicFrames`
  (`New.Variety.IsPeriodMap`, `New.Variety.toRealVectors`, `New.Variety.realVecAction`,
  `New.Variety.realVecAction_toRealVectors`, `New.Variety.IsPeriodMap.complexMul`).
-/

public section
noncomputable section

open Complex Matrix
open scoped TensorProduct

universe u v

namespace TauCeti.CMType

variable {E : Type u} [CommRing E] (Φ : CMType E) (φ₀ : Φ) {n : Type v} [Fintype n]

open scoped Classical in
/-- The **period structure** of `J` on `Φ → n → ℂ` (for a CM field `E`, the coordinates of
`(E ⊗ ℝ)ⁿ` through `Φ`): `y ↦ i • J y` in the coordinate `φ₀` and `y ↦ i • y` in every other
coordinate. -/
def periodStructure (J : Matrix n n ℂ) : (Φ → n → ℂ) →ₗ[ℂ] Φ → n → ℂ :=
  LinearMap.pi fun φ ↦ I • if φ = φ₀ then J.mulVecLin ∘ₗ LinearMap.proj φ else LinearMap.proj φ

variable {Φ φ₀}

/-- In the base coordinate `φ₀` the period structure of `J` acts as `i·J`. -/
@[simp]
theorem periodStructure_apply_self (J : Matrix n n ℂ) (y : Φ → n → ℂ) :
    Φ.periodStructure φ₀ J y φ₀ = I • J *ᵥ y φ₀ := by
  simp [periodStructure]

/-- In a coordinate `φ ≠ φ₀` the period structure acts as multiplication by `i`. -/
@[simp]
theorem periodStructure_apply_of_ne (J : Matrix n n ℂ) (y : Φ → n → ℂ) {φ : Φ} (h : φ ≠ φ₀) :
    Φ.periodStructure φ₀ J y φ = I • y φ := by
  simp [periodStructure, h]

/-- The period structure determines its matrix. -/
theorem periodStructure_injective : Function.Injective (Φ.periodStructure (n := n) φ₀) := by
  intro J J' h
  refine Matrix.ext_iff_mulVec.2 fun v ↦ ?_
  have h₀ := congrFun (LinearMap.congr_fun h fun _ ↦ v) φ₀
  rw [periodStructure_apply_self, periodStructure_apply_self] at h₀
  exact smul_right_injective _ Complex.I_ne_zero h₀

/-- The period structure of `J` is a complex structure, `𝒥 ∘ 𝒥 = -1`, exactly when `J * J = 1`. -/
@[simp]
theorem periodStructure_comp_self_eq_neg_id_iff [DecidableEq n] (J : Matrix n n ℂ) :
    Φ.periodStructure φ₀ J ∘ₗ Φ.periodStructure φ₀ J = -LinearMap.id ↔ J * J = 1 := by
  have key (y : Φ → n → ℂ) : Φ.periodStructure φ₀ J (Φ.periodStructure φ₀ J y) φ₀ =
      -((J * J) *ᵥ y φ₀) := by
    simp [Matrix.mulVec_smul, ← smul_assoc, Matrix.mulVec_mulVec]
  constructor
  · intro h
    refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
    simpa [key] using congr($h (fun _ ↦ v) φ₀)
  · intro h
    ext y φ i
    by_cases hφ : φ = φ₀
    · subst hφ
      simp [key, h]
    · simp [hφ, ← mul_assoc]

omit [Fintype n] in
variable (Φ) in
/-- The image `y ↦ (φ(y_i))_{φ, i}` of `Eⁿ` in `Φ → n → ℂ` (for a CM field `E`, the diagonal
image of `Eⁿ` in `(E ⊗ ℝ)ⁿ`, in the coordinates given by `Φ`). -/
def vecEmbedding : (n → E) →+ Φ → n → ℂ where
  toFun y φ i := (φ : E →+* ℂ) (y i)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

omit [Fintype n] in
@[simp]
theorem vecEmbedding_apply (y : n → E) (φ : Φ) (i : n) :
    Φ.vecEmbedding y φ i = (φ : E →+* ℂ) (y i) :=
  (rfl)

omit [Fintype n] in
/-- The image of `Kⁿ` in `Φ → n → ℂ` determines the vector, for a field `K` with a complex
embedding: a CM type on `K` is then nonempty, and its embeddings are injective. -/
theorem vecEmbedding_injective {K : Type*} [Field K] [Nonempty (K →+* ℂ)] (Ψ : CMType K) :
    Function.Injective (Ψ.vecEmbedding : (n → K) → Ψ → n → ℂ) := by
  obtain ⟨φ, hφ⟩ := Set.ne_empty_iff_nonempty.mp Ψ.coe_ne_empty
  exact fun y y' h ↦ funext fun i ↦ φ.injective (congrFun (congrFun h ⟨φ, hφ⟩) i)

omit [Fintype n] in
variable (Φ) in
/-- **The image of `Eⁿ` spans `Φ → n → ℂ` over `ℝ`** when `E` is a finite reduced `ℚ`-algebra (for
a CM field, `Eⁿ` spans `(E ⊗ ℝ)ⁿ`): in each coordinate this is the surjectivity of the
decomposition `ℝ ⊗ E ≃ Φ → ℂ` (`TauCeti.CMType.realTensorEquiv`). -/
theorem span_range_vecEmbedding [Finite n] [Algebra ℚ E] [Module.Finite ℚ E] [IsReduced E] :
    Submodule.span ℝ (Set.range (Φ.vecEmbedding : (n → E) → Φ → n → ℂ)) = ⊤ := by
  classical
  cases nonempty_fintype n
  set W := Submodule.span ℝ (Set.range (Φ.vecEmbedding : (n → E) → Φ → n → ℂ))
  -- the vectors supported in one coordinate `i`, with values in the image of `ℝ ⊗ E`, lie in `W`
  have hcoord (i : n) (t : ℝ ⊗[ℚ] E) : (fun φ ↦ Pi.single i (Φ.realTensorEquiv t φ)) ∈ W := by
    induction t using TensorProduct.inductionOn with
    | tmul r a =>
      have h : (fun φ ↦ Pi.single i (Φ.realTensorEquiv (r ⊗ₜ[ℚ] a) φ)) =
          r • Φ.vecEmbedding (Pi.single i a) := by
        ext φ j
        by_cases hj : j = i
        · subst hj
          simp [Complex.real_smul]
        · simp [hj]
      rw [h]
      exact W.smul_mem r (Submodule.subset_span ⟨_, rfl⟩)
    | add t t' ht ht' =>
      convert W.add_mem ht ht' using 1
      funext φ
      simp [Pi.single_add]
  refine eq_top_iff.mpr fun v _ ↦ ?_
  have hv : v = ∑ i, fun φ ↦ Pi.single i
      (Φ.realTensorEquiv (Φ.realTensorEquiv.symm fun φ ↦ v φ i) φ) := by
    ext φ j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  exact W.sum_mem fun i _ ↦ hcoord i _

variable (Φ) in
/-- The action of a matrix `z ∈ Mₙ(E)` on `Φ → n → ℂ`: the matrix `φ(z)` in the coordinate `φ`
(for a CM field `E`, the action of `z` on `(E ⊗ ℝ)ⁿ`). -/
def matrixAction (z : Matrix n n E) : (Φ → n → ℂ) →ₗ[ℂ] Φ → n → ℂ :=
  LinearMap.pi fun φ ↦ (z.map (φ : E →+* ℂ)).mulVecLin ∘ₗ LinearMap.proj φ

@[simp]
theorem matrixAction_apply (z : Matrix n n E) (y : Φ → n → ℂ) (φ : Φ) :
    Φ.matrixAction z y φ = z.map (φ : E →+* ℂ) *ᵥ y φ :=
  (rfl)

@[simp]
theorem matrixAction_one [DecidableEq n] : Φ.matrixAction (1 : Matrix n n E) = LinearMap.id := by
  ext y φ i
  simp

/-- The zero matrix acts on `Φ → n → ℂ` as zero. -/
@[simp]
theorem matrixAction_zero : Φ.matrixAction (0 : Matrix n n E) = 0 := by
  ext y φ i
  simp

/-- The action of `Mₙ(E)` on `Φ → n → ℂ` is additive in the matrix. -/
theorem matrixAction_add (z z' : Matrix n n E) :
    Φ.matrixAction (z + z') = Φ.matrixAction z + Φ.matrixAction z' := by
  ext y φ i
  simp [Matrix.map_add, Matrix.add_mulVec]

/-- The action of `Mₙ(E)` on `Φ → n → ℂ` is compatible with subtraction in the matrix. -/
theorem matrixAction_sub (z z' : Matrix n n E) :
    Φ.matrixAction (z - z') = Φ.matrixAction z - Φ.matrixAction z' := by
  ext y φ i
  simp [Matrix.map_sub, Matrix.sub_mulVec]

/-- The action of `Mₙ(E)` on `Φ → n → ℂ` is multiplicative. -/
theorem matrixAction_mul (z z' : Matrix n n E) :
    Φ.matrixAction (z * z') = Φ.matrixAction z ∘ₗ Φ.matrixAction z' := by
  ext y φ i
  simp [Matrix.map_mul]

/-- The action of `Mₙ(E)` on `Φ → n → ℂ` extends its action on `Eⁿ`. -/
@[simp]
theorem matrixAction_vecEmbedding (z : Matrix n n E) (y : n → E) :
    Φ.matrixAction z (Φ.vecEmbedding y) = Φ.vecEmbedding (z *ᵥ y) := by
  ext φ i
  simp [Matrix.mulVec, dotProduct, map_sum]

/-- `matrixAction_mul`, applied to a vector. -/
theorem matrixAction_mul_apply (z z' : Matrix n n E) (y : Φ → n → ℂ) :
    Φ.matrixAction (z * z') y = Φ.matrixAction z (Φ.matrixAction z' y) := by
  rw [matrixAction_mul, LinearMap.comp_apply]

/-- The inverse of `z ∈ GL_n(E)` undoes its action on `Φ → n → ℂ`. -/
@[simp]
theorem matrixAction_inv_matrixAction [DecidableEq n] (z : GL n E) (y : Φ → n → ℂ) :
    Φ.matrixAction (z : Matrix n n E)⁻¹ (Φ.matrixAction z y) = y := by
  rw [← matrixAction_mul_apply, ← Matrix.coe_units_inv, Units.inv_mul, matrixAction_one,
    LinearMap.id_apply]

/-- **Change of rational basis for period structures**: `z ∈ GL_n(E)` carries the period
structure of `J` to that of `φ₀(z) J φ₀(z)⁻¹`. -/
theorem matrixAction_periodStructure [DecidableEq n] (z : GL n E) (J : Matrix n n ℂ)
    (y : Φ → n → ℂ) :
    Φ.matrixAction z (Φ.periodStructure φ₀ J y) = Φ.periodStructure φ₀
      (ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) z) • J)
      (Φ.matrixAction z y) := by
  -- `φ₀(z)⁻¹ φ₀(z) = 1`, in the `simp` normal form of the inverse of `GeneralLinearGroup.map`
  have hz : ((z : Matrix n n E).map (φ₀ : E →+* ℂ))⁻¹ * (z : Matrix n n E).map (φ₀ : E →+* ℂ) =
      1 := by
    rw [← GeneralLinearGroup.val_map_apply, ← Matrix.coe_units_inv, Units.inv_mul]
  ext φ i
  by_cases hφ : φ = φ₀
  · subst hφ
    simp [ConjAct.units_smul_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc, hz]
  · simp [hφ, Matrix.mulVec_smul]

/-- The scalar matrix `c ∈ E` acts on `Φ → n → ℂ` as the complex number `φ(c)` in the
coordinate `φ`. -/
theorem matrixAction_scalar_apply [DecidableEq n] (c : E) (y : Φ → n → ℂ) (φ : Φ) :
    Φ.matrixAction (scalar n c) y φ = (φ : E →+* ℂ) c • y φ := by
  ext i
  simp [Matrix.mulVec_diagonal]

/-- **Scalars commute with the period structure**: the scalar matrix `c ∈ E` acts on
`Φ → n → ℂ` as the complex number `φ(c)` in the coordinate `φ`, which commutes with `i • J` and
with `i`. -/
theorem matrixAction_scalar_periodStructure [DecidableEq n] (c : E) (J : Matrix n n ℂ)
    (y : Φ → n → ℂ) :
    Φ.matrixAction (scalar n c) (Φ.periodStructure φ₀ J y) =
      Φ.periodStructure φ₀ J (Φ.matrixAction (scalar n c) y) := by
  funext φ
  rw [matrixAction_scalar_apply]
  by_cases hφ : φ = φ₀
  · subst hφ
    rw [periodStructure_apply_self, periodStructure_apply_self, matrixAction_scalar_apply,
      Matrix.mulVec_smul, smul_comm]
  · rw [periodStructure_apply_of_ne _ _ hφ, periodStructure_apply_of_ne _ _ hφ,
      matrixAction_scalar_apply, smul_comm]

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V]

/-- A **period map for `J`**: a real-linear isomorphism `Q` from `Φ → n → ℂ` (for a CM field `E`,
the coordinates of `(E ⊗ ℝ)ⁿ` through `Φ`) onto a complex vector space `V` whose real structure
is the restriction of its complex one, carrying the period structure of `J` (`i·J` at `φ₀`, `i`
elsewhere) to multiplication by `i`. -/
structure IsPeriodMap (Φ : CMType E) (φ₀ : Φ) (J : Matrix n n ℂ) [IsScalarTower ℝ ℂ V]
    (Q : (Φ → n → ℂ) ≃ₗ[ℝ] V) : Prop where
  /-- `Q` carries the period structure to multiplication by `i`. -/
  map_periodStructure (y : Φ → n → ℂ) : Q (Φ.periodStructure φ₀ J y) = I • Q y

/-- Unfolding `IsPeriodMap`: `Q (𝒥 y) = i • Q y` for every `y`. -/
@[simp]
theorem isPeriodMap_iff [IsScalarTower ℝ ℂ V] {J : Matrix n n ℂ} {Q : (Φ → n → ℂ) ≃ₗ[ℝ] V} :
    IsPeriodMap Φ φ₀ J Q ↔ ∀ y, Q (Φ.periodStructure φ₀ J y) = I • Q y :=
  ⟨fun h ↦ h.map_periodStructure, fun h ↦ ⟨h⟩⟩

/-- A period map for `J` exists only if `J * J = 1`: applying it twice, `𝒥 ∘ 𝒥` becomes
multiplication by `i² = -1`. -/
theorem IsPeriodMap.mul_self_eq_one [DecidableEq n] [IsScalarTower ℝ ℂ V] {J : Matrix n n ℂ}
    {Q : (Φ → n → ℂ) ≃ₗ[ℝ] V} (hQ : IsPeriodMap Φ φ₀ J Q) : J * J = 1 := by
  refine (periodStructure_comp_self_eq_neg_id_iff (Φ := Φ) (φ₀ := φ₀) J).1 <|
    LinearMap.ext fun y ↦ Q.injective ?_
  simp [hQ.map_periodStructure, smul_smul]

/-- For `J * J = 1` a period map for `J` exists: the identity of `Φ → n → ℂ`, onto the same real
space with the complex structure in which `i` acts as the period structure of `J`. -/
theorem exists_isPeriodMap [DecidableEq n] {J : Matrix n n ℂ} (hJ : J * J = 1) :
    ∃ (W : Type (max u v)) (_ : AddCommGroup W) (_ : Module ℝ W) (_ : Module ℂ W)
      (_ : IsScalarTower ℝ ℂ W) (Q : (Φ → n → ℂ) ≃ₗ[ℝ] W), IsPeriodMap Φ φ₀ J Q := by
  -- the square law `𝒥 ∘ 𝒥 = -1`, restricted to real scalars
  have hsq := congrArg (LinearMap.restrictScalars ℝ)
    ((periodStructure_comp_self_eq_neg_id_iff (Φ := Φ) (φ₀ := φ₀) J).2 hJ)
  rw [LinearMap.restrictScalars_comp, LinearMap.restrictScalars_neg,
    LinearMap.restrictScalars_id] at hsq
  let A : AlmostComplexStructure (Φ → n → ℂ) := ⟨(Φ.periodStructure φ₀ J).restrictScalars ℝ, hsq⟩
  -- `A` acts as the period structure, by its definition
  have hA (y : Φ → n → ℂ) : A y = Φ.periodStructure φ₀ J y := LinearMap.restrictScalars_apply ..
  let := A.complexModule
  have := A.complexModule_isScalarTower
  refine ⟨Φ → n → ℂ, inferInstance, inferInstance, A.complexModule, this, .refl ℝ _, ⟨fun y ↦ ?_⟩⟩
  rw [LinearEquiv.refl_apply, LinearEquiv.refl_apply, A.complexModule_I_smul, hA]

/-- **Transport through period maps.** For period maps `Q` for `J` and `Q'` for `J'`, a
real-linear map `F` between the coordinate spaces becomes complex-linear after transport,
`Q' ∘ F ∘ Q⁻¹ = G` for a complex-linear `G : V →ₗ[ℂ] V'`, exactly when `F` intertwines the two
period structures. -/
theorem IsPeriodMap.exists_restrictScalars_eq_iff [IsScalarTower ℝ ℂ V] {J : Matrix n n ℂ}
    {Q : (Φ → n → ℂ) ≃ₗ[ℝ] V} {E' : Type*} [CommRing E'] {Φ' : CMType E'} {φ₀' : Φ'}
    {n' : Type*} [Fintype n'] {J' : Matrix n' n' ℂ} {V' : Type*} [AddCommGroup V'] [Module ℝ V']
    [Module ℂ V'] [IsScalarTower ℝ ℂ V'] {Q' : (Φ' → n' → ℂ) ≃ₗ[ℝ] V'}
    (hQ : IsPeriodMap Φ φ₀ J Q) (hQ' : IsPeriodMap Φ' φ₀' J' Q')
    (F : (Φ → n → ℂ) →ₗ[ℝ] Φ' → n' → ℂ) :
    (∃ G : V →ₗ[ℂ] V', G.restrictScalars ℝ = Q'.toLinearMap ∘ₗ F ∘ₗ Q.symm.toLinearMap) ↔
      ∀ y, F (Φ.periodStructure φ₀ J y) = Φ'.periodStructure φ₀' J' (F y) := by
  constructor
  · rintro ⟨G, hG⟩ y
    have h (x : Φ → n → ℂ) : Q' (F x) = G (Q x) := by
      simpa using (LinearMap.congr_fun hG (Q x)).symm
    apply Q'.injective
    simp [h, hQ.map_periodStructure, hQ'.map_periodStructure]
  · intro h
    refine ⟨LinearMap.complexOfMapISmul _ fun v ↦ ?_,
      LinearMap.restrictScalars_complexOfMapISmul ..⟩
    obtain ⟨y, rfl⟩ := Q.surjective v
    rw [← hQ.map_periodStructure]
    simp [h, hQ'.map_periodStructure]

variable [DecidableEq n] [IsScalarTower ℝ ℂ V] {J : Matrix n n ℂ} {Q : (Φ → n → ℂ) ≃ₗ[ℝ] V}

/-- **Multiplication by `c ∈ E` on `V`**, carried through a period map `Q` for `J`: the map
`Q ∘ c ∘ Q⁻¹`, where `c` acts on `Φ → n → ℂ` as the scalar matrix `c`, that is as `φ(c)` in the
coordinate `φ` (for a CM field `E`, multiplication by `c` on `(E ⊗ ℝ)ⁿ`). It is complex linear, as
scalars commute with the period structure (`TauCeti.CMType.matrixAction_scalar_periodStructure`),
and it is a ring homomorphism in `c`. -/
def IsPeriodMap.scalarAction (hQ : IsPeriodMap Φ φ₀ J Q) : E →+* Module.End ℂ V where
  toFun c := LinearMap.complexOfMapISmul
    (Q.toLinearMap ∘ₗ (Φ.matrixAction (scalar n c)).restrictScalars ℝ ∘ₗ Q.symm.toLinearMap)
    fun v ↦ by
      obtain ⟨y, rfl⟩ := Q.surjective v
      simp [-Matrix.scalar_apply, ← hQ.map_periodStructure, matrixAction_scalar_periodStructure]
  map_one' := by
    ext v
    simp [-Matrix.scalar_apply]
  map_mul' c c' := by
    ext v
    simp [-Matrix.scalar_apply, matrixAction_mul_apply]
  map_zero' := by
    ext v
    simp
  map_add' c c' := by
    ext v
    simp [-Matrix.scalar_apply, matrixAction_add]

/-- Multiplication by `c ∈ E` on `V` corresponds under `Q` to the action of the scalar matrix `c`
on `Φ → n → ℂ`. -/
@[simp]
theorem IsPeriodMap.scalarAction_apply (hQ : IsPeriodMap Φ φ₀ J Q) (c : E) (y : Φ → n → ℂ) :
    hQ.scalarAction c (Q y) = Q (Φ.matrixAction (scalar n c) y) := by
  simp [IsPeriodMap.scalarAction, -Matrix.scalar_apply]

end TauCeti.CMType
