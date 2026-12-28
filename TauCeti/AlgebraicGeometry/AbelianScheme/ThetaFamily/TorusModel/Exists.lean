/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.ThetaFamily.TorusModel
import TauCeti.AlgebraicGeometry.AbelianScheme.ThetaFamily.Rigidity
import TauCeti.AlgebraicGeometry.LineBundle.Theta.Uniformization
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme
import TauCeti.NumberTheory.NumberField.Global.Adeles.Denominator
import TauCeti.NumberTheory.NumberField.Global.Adeles.WeilMatrix

/-!
# Complex objects with full level structure are modelled on theta tori

Let `X` be a theta family for PEL data `D` over a CM field `E`, and `x` an object of `X` over `ℂ`
whose structure map `𝓞_E → ℂ` is the base embedding `φ₀`, with a full level structure `ε`. Let
`e : V → A_x(ℂ)` be a uniformization of the abelian scheme of `x`, and `Q : (E ⊗ ℝ)ⁿ → V` a period
map for a complex matrix `ℓ` such that `e ∘ Q` is `𝓞_E`-linear, sends `y ∈ Eⁿ` to the section of
`ε` at the class of `M y` for an adelic matrix `M`, and vanishes only on `Q (Eⁿ)`. Then `M` is
invertible, and for the frame `g = M⁻¹` there is a polarized period map for `(g, ℓ)` with period
map `Q` on which `e` is a model of `x` whose full level structure is `ε`
(`TauCeti.PELData.ThetaFamily.Object.exists_torusModel_of_isPeriodMap`).

The form of the polarized period map is that of theta coordinates along `e`: the line bundle of
`x`, a projective embedding whose class satisfies the parallelogram law, has theta coordinates
along `e` of a type `(B, χ)` with positive Riemann form `E_B`
(`TauCeti.AlgebraicGeometry.exists_isPositive_hasThetaCoordinates_of_isUniformization`). The
matrix of the polarization is read off the Weil pairing. Lifts of the translations by the sections
`e (a)` and `e (b)` to the `k`-th tensor power of the line bundle commute on products of coordinates
up to the phase `exp (2πi k E_B (b, a))`
(`TauCeti.PELData.ThetaFamily.Object.forall_apply_apply_tensorPowProdSection_eq_smul_iff`), and by
the Weil pairing of `ε` up to `ψ_f (u k ξ zᴴ y)` for a unit `u` of `Ô_ℚ`, when `e (a)` and `e (b)`
are the sections of `ε` at the classes of `y` and `z`
(`TauCeti.PELData.ThetaFamily.Object.FullLevelStructure.exists_zhatUnit_circleExp_riemannForm`).
For `y, z ∈ Eⁿ` and an integer `N ≠ 0` killing the classes of `M y` and `M z`, applied to `y / N`,
`z / N` and `k = N²` this gives `exp (2πi E_B (Q z, Q y)) = ψ_f (u ξ (M z)ᴴ (M y))`. So
`E_B (Q z, Q y) = Tr_{E/ℚ} (ξ zᴴ β y)` for a matrix `β` over `E` with image `u Mᴴ M`
(`TauCeti.GlobalNumberFields.exists_map_eq_and_eq_trace_of_fourierChar_eq`). As `E_B` is
nondegenerate, `β` is invertible, hence so is `M`, and `g = M⁻¹` is a frame for `-β`.

## Main results

* `TauCeti.PELData.ThetaFamily.Object.exists_isPositive_hasThetaCoordinates`: over `ℂ`, the
  coordinates of an object have theta coordinates of a positive type along every uniformization.
* `TauCeti.PELData.ThetaFamily.Object.FullLevelStructure.exists_zhatUnit_circleExp_riemannForm`:
  the Weil pairing of a full level structure is the Riemann form of theta coordinates along a
  uniformization.
* `TauCeti.PELData.ThetaFamily.Object.exists_torusModel_of_isPeriodMap`: an object over `ℂ` with
  structure map `φ₀` and a full level structure `ε`, uniformized compatibly with a period map, has
  a model on a polarized period map with that period map, whose full level structure is `ε`.

## References

* The statement of `exists_torusModel_of_isPeriodMap` follows
  `New.Variety.exists_torusModel_of_isPeriodMap` in
  `src/Lib/Shimura/Uniformisation/ModelExists.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry NumberField TauCeti.AlgebraicGeometry
open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix TauCeti.GlobalNumberFields

open scoped CategoryTheory.MonObj CategoryTheory.Obj NumberField.AdeleRing

namespace TauCeti.PELData.ThetaFamily.Object

open SchemePointTopology

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type} [Fintype n] {D : PELData E Φ φ₀ n} {S : Scheme.{0}}
  {τ : S ⟶ Spec (.of (𝓞 E))} {X : D.ThetaFamily S τ} {x : X.Object (Spec (.of ℂ))}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {e : V →+ Additive (Points (R := ℂ) x.datum.toOver.hom)}

omit [NormedSpace ℂ V] in
/-- Over `ℂ`, the complex point of an object at `z` along `e` is `e z`. -/
theorem complexPointFamily_complex (z : V) : complexPointFamily x e z = (e z).toMul.val := by
  simp only [complexPointFamily, TauCeti.IsScalarTower.toAlgHom_self, mapAlgHom_id]

/-- **Theta coordinates of complex objects.** Over `ℂ`, the coordinates of an object have theta
coordinates of a type with positive Riemann form along every uniformization `e` of its abelian
scheme: they define a projective embedding, whose class satisfies the parallelogram law. -/
theorem exists_isPositive_hasThetaCoordinates (he : IsUniformization e) {L : Submodule ℤ V}
    (hL : e.ker = L.toAddSubgroup) :
    ∃ (D' : AppellHumbertData L) (θ : V → D.dualTorsion → ℂ), D'.IsPositive ∧
      HasThetaCoordinates x.datum.lineBundle.obj x.datum.coordinate (complexPointFamily x e)
        D' θ := by
  have := x.datum.toAbelianScheme.finiteDimensional_of_isUniformization he
  have hB : ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ x.datum.toOver.hom.appTop).hom =
      Scheme.Modules.baseRingToGlobalSections ℂ x.datum.toOver.left :=
    (congrArg CommRingCat.Hom.hom
      (Scheme.Modules.ofHom_baseRingToGlobalSections ℂ x.datum.toOver.left)).symm
  have := x.mono_projectiveMap
  rw [← hB] at this
  rw [show complexPointFamily x e = fun z ↦ (e z).toMul.val from
    funext complexPointFamily_complex]
  exact exists_isPositive_hasThetaCoordinates_of_isUniformization he hL
    x.hasClassLaws.parallelogramLaw x.separatesPointsOver.iSup_nonvanishingLocus_eq_top

/-- **The Weil pairing of a full level structure along a uniformization.** Let `ε` be a full level
structure on an object `x` over `ℂ`, `e` a uniformization of the abelian scheme of `x` with kernel
`L`, and `θ` theta coordinates of type `D'` along `e`. There is a unit `u` of `Ô_ℚ` such that,
whenever the sections of `ε` at the classes of `y, z ∈ 𝔸_fⁿ`, killed by `k`, are `e (a)` and
`e (b)`, the phase `exp (2πi k E_{D'} (b, a))` is `ψ_f (u k ξ zᴴ y)`. -/
theorem FullLevelStructure.exists_zhatUnit_circleExp_riemannForm (ε : FullLevelStructure X x)
    (he : IsUniformization e) {L : Submodule ℤ V}
    (hL : e.ker = L.toAddSubgroup) {D' : AppellHumbertData L} {θ : V → D.dualTorsion → ℂ}
    (hθ : HasThetaCoordinates x.datum.lineBundle.obj x.datum.coordinate (complexPointFamily x e)
      D' θ) :
    ∃ u : (integralAdeles ℤ ℚ)ˣ, ∀ (k : ℕ) (y z : n → 𝔸ᶠ[E]) (a b : V),
      k • adelicClass y = 0 → k • adelicClass z = 0 →
      (ε.torsionPoint (adelicClass y)).toMul =
        (unitHomMulEquiv x.datum.toOver).symm (e a).toMul →
      (ε.torsionPoint (adelicClass z)).toMul =
        (unitHomMulEquiv x.datum.toOver).symm (e b).toMul →
      Circle.exp (2 * Real.pi * (k * D'.riemannForm b a)) =
        finiteAdeleAddChar E
          (zhatUnitsMap E u * (k * (algebraMap E 𝔸ᶠ[E] D.xi * (star z ⬝ᵥ y)))) := by
  have := x.datum.toAbelianScheme.finiteDimensional_of_isUniformization he
  obtain ⟨u, hu⟩ := ε.exists_zhatUnit_weilPairing (RingHom.id ℂ)
  refine ⟨u, fun k y z a b hy hz ha hb ↦ ?_⟩
  obtain ⟨c, hc, hcomm⟩ := hu k y z hy hz
  obtain ⟨Φ₀, hΦ₀⟩ := ε.exists_isSectionLift hy
  obtain ⟨Ψ₀, hΨ₀⟩ := ε.exists_isSectionLift hz
  have hΦ₁ := hΦ₀
  have hΨ₁ := hΨ₀
  rw [ha] at hΦ₁
  rw [hb] at hΨ₁
  have key := (forall_apply_apply_tensorPowProdSection_eq_smul_iff x he hL hθ hΦ₁ hΨ₁ c).1
    (hcomm Φ₀ Ψ₀ hΦ₀ hΨ₀)
  rw [Algebra.algebraMap_self_apply] at key
  rw [RingHom.id_apply, key] at hc
  rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← LinearMap.smul_apply, ← map_nsmul]
  exact Circle.coe_inj.1 hc


/-- The adelic identity behind the rescaling of the Weil pairing: for vectors `Y, Z` of `𝔸_fⁿ`,
`ξ (N Z)ᴴ (u Mᴴ M) (N Y) = u N² ξ (M Z)ᴴ (M Y)`. -/
private theorem algebraMap_mul_star_nsmul_dotProduct (M : Matrix n n 𝔸ᶠ[E]) (ξ u : 𝔸ᶠ[E])
    (N : ℕ) (Y Z : n → 𝔸ᶠ[E]) :
    ξ * (star (N • Z) ⬝ᵥ (u • (star M * M)) *ᵥ (N • Y)) =
      u * (((N * N : ℕ) : 𝔸ᶠ[E]) * (ξ * (star (M *ᵥ Z) ⬝ᵥ (M *ᵥ Y)))) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, star_nsmul, smul_mulVec, mulVec_smul,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, star_eq_conjTranspose]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- **The Weil pairing on rational vectors.** Let `ε` be a full level structure on an object `x`
over `ℂ`, `e` a uniformization with theta coordinates of type `D'`, `Q` a real linear map from
`(E ⊗ ℝ)ⁿ` and `M` an adelic matrix such that `e (Q y)` is the section of `ε` at the class of `M y`
for `y ∈ Eⁿ`. There is a unit `u` of `Ô_ℚ` with
`exp (2πi E_{D'} (Q z, Q y)) = ψ_f (ξ zᴴ (u Mᴴ M) y)` for all `y, z ∈ Eⁿ`. -/
private theorem exists_fourierChar_riemannForm_eq (ε : FullLevelStructure X x)
    (he : IsUniformization e) {L : Submodule ℤ V}
    (hL : e.ker = L.toAddSubgroup) {D' : AppellHumbertData L} {θ : V → D.dualTorsion → ℂ}
    (hθ : HasThetaCoordinates x.datum.lineBundle.obj x.datum.coordinate (complexPointFamily x e)
      D' θ) (Q : (Φ → n → ℂ) →ₗ[ℝ] V) (M : Matrix n n 𝔸ᶠ[E])
    (hM : ∀ y : n → E, (ε.torsionPoint (M.mulVecQuotient y)).toMul =
      (unitHomMulEquiv x.datum.toOver).symm (e (Q (Φ.vecEmbedding y))).toMul) :
    ∃ u : (integralAdeles ℤ ℚ)ˣ, ∀ y z : n → E,
      Real.fourierChar (D'.riemannForm (Q (Φ.vecEmbedding z)) (Q (Φ.vecEmbedding y))) =
        finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] D.xi *
          ((fun i ↦ algebraMap E 𝔸ᶠ[E] (star (z i))) ⬝ᵥ
            ((zhatUnitsMap E u : 𝔸ᶠ[E]) • (star M * M)) *ᵥ fun j ↦ algebraMap E 𝔸ᶠ[E] (y j))) := by
  obtain ⟨u, hu⟩ := ε.exists_zhatUnit_circleExp_riemannForm he hL hθ
  refine ⟨u, fun y z ↦ ?_⟩
  -- an integer `N ≠ 0` killing the classes of `M y` and `M z`
  obtain ⟨N₁, hN₁, h₁⟩ := NumberField.FiniteAdeleRing.exists_nsmul_adeleQuotient_eq_zero
    (M.mulVecQuotient y)
  obtain ⟨N₂, hN₂, h₂⟩ := NumberField.FiniteAdeleRing.exists_nsmul_adeleQuotient_eq_zero
    (M.mulVecQuotient z)
  set N := N₁ * N₂
  have hN : (N : E) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero hN₁ hN₂)
  -- the vectors `y / N` and `z / N`
  have hdiv (w : n → E) : N • ((N : E)⁻¹ • w) = w := by
    rw [← Nat.cast_smul_eq_nsmul E, smul_smul, mul_inv_cancel₀ hN, one_smul]
  have halg (w : n → E) : (fun i ↦ algebraMap E 𝔸ᶠ[E] (w i)) =
      N • fun i ↦ algebraMap E 𝔸ᶠ[E] (((N : E)⁻¹ • w) i) := by
    conv_lhs => rw [← hdiv w]
    ext i
    simp
  have hq (w : n → E) : M.mulVecQuotient w = adelicClass (M *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (w i)) :=
    funext (mulVecQuotient_apply M w)
  have hcls (w : n → E) {N₀ : ℕ} (hN₀ : N₀ ∣ N) (h : N₀ • M.mulVecQuotient w = 0) :
      (N * N) • adelicClass (M *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (((N : E)⁻¹ • w) i)) = 0 := by
    obtain ⟨c, hc⟩ := hN₀
    rw [← hq, mul_nsmul, ← map_nsmul, hdiv, hc, mul_nsmul, h, nsmul_zero]
  have key := hu (N * N) _ _ (Q (Φ.vecEmbedding ((N : E)⁻¹ • y)))
    (Q (Φ.vecEmbedding ((N : E)⁻¹ • z))) (hcls y (Dvd.intro _ rfl) h₁)
    (hcls z (Dvd.intro_left _ rfl) h₂) (hq _ ▸ hM _) (hq _ ▸ hM _)
  have hQ (w : n → E) : Q (Φ.vecEmbedding w) = N • Q (Φ.vecEmbedding ((N : E)⁻¹ • w)) := by
    rw [← map_nsmul, ← map_nsmul, hdiv]
  rw [Real.fourierChar_apply', hQ y, hQ z]
  simp only [map_nsmul, LinearMap.smul_apply, smul_smul]
  rw [nsmul_eq_mul, key, halg y, show (fun i ↦ algebraMap E 𝔸ᶠ[E] (star (z i))) =
      star fun i ↦ algebraMap E 𝔸ᶠ[E] (z i) from funext fun i ↦ algebraMap_star_comm _, halg z,
    algebraMap_mul_star_nsmul_dotProduct]


/-- If `E_B (Q z, Q y) = Tr_{E/ℚ} (ξ zᴴ β y)` on `Eⁿ` for a form `B` with positive Riemann form and
a real linear isomorphism `Q` from `(E ⊗ ℝ)ⁿ`, then `β y = 0` only for `y = 0`: otherwise `Q y`
would pair trivially under `E_B` with the real span of `Q (Eⁿ)`, which is `V`. -/
private theorem eq_zero_of_mulVec_eq_zero {B : V →L[ℝ] V →L[ℂ] ℂ}
    (hB : B.HasPositiveRiemannForm) (Q : (Φ → n → ℂ) ≃ₗ[ℝ] V) {ξ : E} {β : Matrix n n E}
    (hβ : ∀ y z : n → E, B.riemannForm (Q (Φ.vecEmbedding z)) (Q (Φ.vecEmbedding y)) =
      Algebra.trace ℚ E (ξ * (star z ⬝ᵥ β *ᵥ y)))
    {y : n → E} (hy : β *ᵥ y = 0) : y = 0 := by
  -- `w ↦ E_B (Q w, Q y)` vanishes on `Eⁿ`, which spans `(E ⊗ ℝ)ⁿ`
  have h0 : B.riemannForm.flip (Q (Φ.vecEmbedding y)) ∘ₗ Q.toLinearMap = 0 :=
    LinearMap.ext_on_range (CMType.span_range_vecEmbedding Φ) fun z ↦ by
      simp [hβ, hy]
  by_contra hne
  have hQ : Q (Φ.vecEmbedding y) ≠ 0 := fun h ↦
    hne (CMType.vecEmbedding_injective Φ (by rw [Q.map_eq_zero_iff.1 h, map_zero]))
  have := ContinuousLinearMap.hasPositiveRiemannForm_iff.1 hB _ hQ
  have h1 := LinearMap.congr_fun h0 (Q.symm (Complex.I • Q (Φ.vecEmbedding y)))
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    LinearEquiv.apply_symm_apply, LinearMap.zero_apply] at h1
  exact this.ne' h1

/-- **Invertibility of the adelic matrix.** If the image of a matrix `β` over `E` with `β y = 0`
only for `y = 0` is `u Mᴴ M` for a unit `u`, then `M` is invertible. -/
private theorem isUnit_det_of_map_eq [DecidableEq n] {β : Matrix n n E}
    (hβ : ∀ y : n → E, β *ᵥ y = 0 → y = 0) {M : Matrix n n 𝔸ᶠ[E]} {u : 𝔸ᶠ[E]ˣ}
    (hM : β.map (algebraMap E 𝔸ᶠ[E]) = (u : 𝔸ᶠ[E]) • (star M * M)) : IsUnit M.det := by
  have hdet : β.det ≠ 0 := fun h ↦ by
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    exact hv (hβ v hv0)
  have h := (Ne.isUnit hdet).map (algebraMap E 𝔸ᶠ[E])
  rw [RingHom.map_det, RingHom.mapMatrix_apply, hM, det_smul, det_mul] at h
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right h)

/-- **The frame of the adelic matrix.** If the image of `β` is `u Mᴴ M` for a unit `u` of `Ô_ℚ`,
then `M⁻¹` is a frame for `-β`. -/
private theorem isFrameFor_neg [DecidableEq n] {β : Matrix n n E} {M : Matrix n n 𝔸ᶠ[E]}
    (hdet : IsUnit M.det) {u : (integralAdeles ℤ ℚ)ˣ}
    (hM : β.map (algebraMap E 𝔸ᶠ[E]) = (zhatUnitsMap E u : 𝔸ᶠ[E]) • (star M * M)) :
    IsFrameFor E (-β) ((isUnit_iff_isUnit_det M).2 hdet).unit⁻¹ := by
  refine isFrameFor_iff.2 ⟨-u, ?_⟩
  have hdet' : IsUnit (star M).det := by
    rw [star_eq_conjTranspose, det_conjTranspose]
    exact hdet.star
  rw [coe_units_inv, IsUnit.unit_spec, Matrix.map_neg _ fun a ↦ map_neg _ a, hM,
    star_eq_conjTranspose,
    conjTranspose_nonsing_inv, ← star_eq_conjTranspose]
  simp only [coe_zhatUnitsMap, Units.val_neg, NegMemClass.coe_neg, map_neg]
  rw [neg_smul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
    Matrix.smul_mul, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet', Matrix.one_mul,
    mul_nonsing_inv _ hdet]


/-- **The polarized period map of a uniformized object.** In the situation of
`TauCeti.PELData.ThetaFamily.Object.exists_torusModel_of_isPeriodMap`, given theta coordinates of a
positive type `(B, χ)` along `e`, the adelic matrix `M` is invertible, and there is a polarized
period map for `(M⁻¹, ℓ)` with period map `Q` and form `B`. -/
private theorem exists_polarizedPeriodMap [DecidableEq n] (ε : FullLevelStructure X x)
    (he : IsUniformization e) {L : Submodule ℤ V}
    (hL : e.ker = L.toAddSubgroup) {D' : AppellHumbertData L} {θ : V → D.dualTorsion → ℂ}
    (hpos : D'.IsPositive)
    (hθ : HasThetaCoordinates x.datum.lineBundle.obj x.datum.coordinate (complexPointFamily x e)
      D' θ) {ℓ : Matrix n n ℂ} {Q : (Φ → n → ℂ) ≃ₗ[ℝ] V} (hQ : Φ.IsPeriodMap φ₀ ℓ Q)
    (M : Matrix n n 𝔸ᶠ[E])
    (hM : ∀ y : n → E, (ε.torsionPoint (M.mulVecQuotient y)).toMul =
      (unitHomMulEquiv x.datum.toOver).symm (e (Q (Φ.vecEmbedding y))).toMul) :
    ∃ (g : GL n 𝔸ᶠ[E]) (Y : PolarizedPeriodMap D g ℓ V),
      (↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) = M ∧ Y.periodMap = Q ∧ Y.form = D'.form := by
  obtain ⟨u, hu⟩ := exists_fourierChar_riemannForm_eq ε he hL hθ Q.toLinearMap M hM
  -- the matrix `β` over `E` with `E_B (Q z, Q y) = Tr (ξ zᴴ β y)`, whose image is `u Mᴴ M`
  obtain ⟨β, hβM, hβ⟩ := exists_map_eq_and_eq_trace_of_fourierChar_eq
    (fun y ↦ AddMonoidHom.mk' (fun z ↦ D'.riemannForm (Q (Φ.vecEmbedding z))
      (Q (Φ.vecEmbedding y))) fun _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun h ↦ by simpa [h] using D.im_xi_pos φ₀) _ hu
  have hpos' : D'.form.HasPositiveRiemannForm := ContinuousLinearMap.hasPositiveRiemannForm_iff.2
    fun v hv ↦ by simpa only [AppellHumbertData.riemannForm_eq_form_riemannForm] using
      D'.isPositive_iff.1 hpos v hv
  have hdet := isUnit_det_of_map_eq (fun y hy ↦ eq_zero_of_mulVec_eq_zero hpos' Q (fun y z ↦ by
    simpa only [AddMonoidHom.mk'_apply, AppellHumbertData.riemannForm_eq_form_riemannForm] using
      hβ y z) hy) hβM
  refine ⟨((isUnit_iff_isUnit_det M).2 hdet).unit⁻¹,
    { formMatrix := -β
      isFrameFor := isFrameFor_neg hdet hβM
      periodMap := Q
      isPeriodMap := hQ
      form := D'.form
      re_form_comm := D'.re_form_comm
      hasPositiveRiemannForm := hpos'
      riemannForm_periodMap_vecEmbedding := fun y z ↦ ?_ }, by simp, rfl, rfl⟩
  -- `E_B (Q y, Q z) = -E_B (Q z, Q y) = -Tr (ξ zᴴ β y)`
  have h := hβ y z
  simp only [AddMonoidHom.mk'_apply] at h
  rw [ContinuousLinearMap.riemannForm_swap, ← AppellHumbertData.riemannForm_eq_form_riemannForm,
    h, neg_mulVec, dotProduct_neg, mul_neg, map_neg, Rat.cast_neg]

/-- **Complex objects with full level structure are modelled on theta tori.** Let `x` be an
object of a theta family over `ℂ` whose structure map `𝓞_E → ℂ` is `φ₀`, `ε` a full level structure
on `x`, and `e : V → A_x(ℂ)` a uniformization of its abelian scheme. Let `Q : (E ⊗ ℝ)ⁿ → V` be a
period map for `ℓ` such that `e ∘ Q` is `𝓞_E`-linear, sends `y ∈ Eⁿ` to the section of `ε` at the
class of `M y` for an adelic matrix `M`, and vanishes only on `Q (Eⁿ)`. Then `M` is invertible, and
for the frame `g = M⁻¹` there is a polarized period map `Y` for `(g, ℓ)` with period map `Q` and a
model of `x` on `Y` with uniformization `e`, whose full level structure is `ε`. -/
theorem exists_torusModel_of_isPeriodMap [DecidableEq n]
    (hx : ∀ c : 𝓞 E, x.baseHom c = (φ₀ : E →+* ℂ) c) (ε : FullLevelStructure X x)
    (he : IsUniformization e) {ℓ : Matrix n n ℂ} {Q : (Φ → n → ℂ) ≃ₗ[ℝ] V}
    (hQ : Φ.IsPeriodMap φ₀ ℓ Q)
    (hQc : ∀ (c : 𝓞 E) (w : Φ → n → ℂ),
      (e (Q (Φ.matrixAction (scalar n (algebraMap (𝓞 E) E c)) w))).toMul.val =
        (e (Q w)).toMul.val ≫ (x.datum.action c).asHom.hom.hom.hom.left)
    (M : Matrix n n 𝔸ᶠ[E])
    (hM : ∀ y : n → E, (ε.torsionPoint (M.mulVecQuotient y)).toMul =
      (unitHomMulEquiv x.datum.toOver).symm (e (Q (Φ.vecEmbedding y))).toMul)
    (hker : ∀ v, e v = 0 → ∃ y : n → E, Q (Φ.vecEmbedding y) = v) :
    ∃ (g : GL n 𝔸ᶠ[E]) (Y : PolarizedPeriodMap D g ℓ V) (m : x.TorusModel Y),
      (↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) = M ∧ Y.periodMap = Q ∧ m.expMap = e ∧
        m.fullLevelStructure = ε := by
  have hL : e.ker = e.ker.toIntSubmodule.toAddSubgroup :=
    (AddSubgroup.toIntSubmodule_toAddSubgroup _).symm
  obtain ⟨D', θ, hpos, hθ⟩ := exists_isPositive_hasThetaCoordinates he hL
  obtain ⟨g, Y, hg, rfl, hform⟩ := exists_polarizedPeriodMap ε he hL hpos hθ hQ M hM
  have hcls : g.torsionClass = M.mulVecQuotient := LinearMap.ext fun y ↦ funext fun i ↦ by
    rw [Matrix.GeneralLinearGroup.torsionClass_apply, mulVecQuotient_apply, hg]
  -- the uniformization vanishes at `Q y` exactly when `[y]_g = 0`, so its kernel is `Λ_0`
  have hz (y : n → E) : e (Y.periodPoint y) = 0 ↔ g.torsionClass y = 0 := by
    rw [PolarizedPeriodMap.periodPoint_apply, hcls,
      ← (injective_iff_map_eq_zero' _).1 ε.torsionPoint_injective,
      ← toMul_eq_one (x := ε.torsionPoint _), hM, MulEquiv.map_eq_one_iff, toMul_eq_one]
  have hker' : e.ker = Y.periodLattice.toAddSubgroup := by
    ext v
    rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, PolarizedPeriodMap.mem_latticeOver]
    refine ⟨fun hv ↦ ?_, fun ⟨y, hy, hyv⟩ ↦ hyv ▸ (hz y).2 (AddSubgroup.mem_bot.1 hy)⟩
    obtain ⟨y, rfl⟩ := hker v hv
    rw [← PolarizedPeriodMap.periodPoint_apply] at hv
    exact ⟨y, AddSubgroup.mem_bot.2 ((hz y).1 hv), PolarizedPeriodMap.periodPoint_apply _ _⟩
  have hle : Y.periodLattice ≤ e.ker.toIntSubmodule := fun v hv ↦ by
    rw [← Submodule.mem_toAddSubgroup, ← hL, hker']
    exact hv
  let m : x.TorusModel Y :=
    { algebraMap_baseHom := fun c ↦ (Algebra.algebraMap_self_apply _).trans (hx c)
      expMap := e
      isUniformization := he
      ker_expMap := hker'
      expMap_scalarAction := fun c v ↦ by
        obtain ⟨w, rfl⟩ := Y.periodMap.surjective v
        rw [Y.scalarAction_periodMap]
        exact hQc c w
      levelPoint_left := fun l ↦ by
        obtain ⟨y, hy, hya⟩ := Y.exists_periodPoint_eq_liftPoint l
        rw [← ε.torsionPoint_levelTorsion, ← hya, ← hy, hcls, hM, unitHomMulEquiv_symm_apply_left,
          PolarizedPeriodMap.periodPoint_apply]
      appellHumbertData := D'.restrict hle
      appellHumbertData_form := (D'.form_restrict hle).trans hform.symm
      exists_hasThetaCoordinates := ⟨θ, ⟨fun i ↦ D'.thetaSpace_le_thetaSpace_restrict hle
        (hθ.mem_thetaSpace i), hθ.isHomogeneousCoordinates⟩⟩ }
  refine ⟨g, Y, m, hg, rfl, rfl, FullLevelStructure.ext (AddMonoidHom.ext fun t ↦ ?_)⟩
  obtain ⟨y, rfl⟩ := g.torsionClass_surjective t
  refine Additive.toMul.injective (Over.OverMorphism.ext ?_)
  rw [m.fullLevelStructure_torsionPoint_left y, hcls, hM, unitHomMulEquiv_symm_apply_left,
    PolarizedPeriodMap.periodPoint_apply]

end TauCeti.PELData.ThetaFamily.Object
