/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.ThetaFamily.TorusModel
import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.LineBundle.Theta.Isomorphism

/-!
# Homomorphisms of objects modelled on theta tori

Let `x` and `x'` be objects of a theta family over a ring `O` with a homomorphism to `ℂ`,
with models (`TauCeti.PELData.ThetaFamily.Object.TorusModel`) on polarized period maps `Y` for
`(g, ℓ)` onto `V` and `Y'` for `(g', ℓ')` onto `V'`, with uniformizations `e` and `e'`. A
homomorphism `ψ` of their abelian schemes lifts to a `ℂ`-linear map `F : V → V'` with
`e' (F v) = ψ (e v)` (`TauCeti.PELData.ThetaFamily.Object.TorusModel.liftHom`, by
`SchemePointTopology.IsUniformization.linearLift`). It maps `Λ_0` into `Λ_0'`, and it commutes with
multiplication by `𝓞_E` when `ψ` is `𝓞_E`-linear. Such a map is a rational matrix `z` in the
coordinates `(E ⊗ ℝ)ⁿ` of the period maps
(`TauCeti.PolarizedPeriodMap.exists_matrix_of_mapsTo`): a rational vector is torsion modulo
`Λ_0`, so its image is rational, and `Eⁿ` spans `(E ⊗ ℝ)ⁿ` over `ℝ`.

If `ψ` pulls the class of the line bundle `N'` of `x'` back to the `r`-th power of that of `x`, the
bundles `N^r` and `ψ^* N'` are isomorphic and carry theta coordinates of types `r • (B, χ)` and
`F^* (B', χ')`, so `F` pulls the Riemann form `E_B'` back to `r E_B`
(`TauCeti.PELData.ThetaFamily.Object.TorusModel.riemannForm_liftHom`). For `r ≠ 0` this makes `F`
injective and `z` invertible, gives the trace forms of `β_Y` and `zᴴ β_Y' z`, and, as `F` is complex
linear, `z` carries the period structure of `ℓ` to that of `ℓ'` (AS 6.2 (d),
`TauCeti.PELData.ThetaFamily.Object.TorusModel.exists_matrix_of_hom`). Over a valuative arc,
`ψ` then sends the section of the full level structure at `[y]_g` to the one at `[z y]_g'`
(`TauCeti.PELData.ThetaFamily.Object.TorusModel.fullStructure_torsionPoint_comp`).

## Main definitions

* `TauCeti.PELData.ThetaFamily.Object.TorusModel.liftHom`: the linear lift of a homomorphism.

## Main results

* `TauCeti.PolarizedPeriodMap.exists_matrix_of_mapsTo`: maps of period lattices commuting with
  `𝓞_E` are rational matrices.
* `TauCeti.PELData.ThetaFamily.Object.TorusModel.riemannForm_liftHom`: the linear lift pulls
  `E_B'` back to `r E_B`.
* `TauCeti.PELData.ThetaFamily.Object.TorusModel.exists_matrix_of_hom`: homomorphisms of modelled
  objects are rational matrices (AS 6.2 (d)).
* `TauCeti.PELData.ThetaFamily.Object.TorusModel.fullStructure_torsionPoint_comp`: over a
  valuative arc, such a homomorphism sends the section at `[y]_g` to the section at `[z y]_g'`.

## References

* Adapted from `New.ThetaObject.TorusModel.exists_matrix_of_hom`,
  `New.ThetaObject.TorusModel.torsionPoint_comp` and the private lemma
  `exists_matrix_of_maps_periodLattice` in `src/Lib/Shimura/Uniformisation/TorusModel.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry NumberField TauCeti.AlgebraicGeometry
open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix

open scoped CategoryTheory.MonObj CategoryTheory.Obj NumberField.AdeleRing

namespace TauCeti.PolarizedPeriodMap

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g g' : GL n 𝔸ᶠ[E]}
  {ℓ ℓ' : Matrix n n ℂ} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V']

/-- **Maps of period lattices are rational matrices.** A real linear map `F : V → V'` that maps
the period lattice `Λ_0` of `Y` into that of `Y'` and commutes with multiplication by `𝓞_E` is
given through the period maps by a matrix `z` over `E`: `F (Q w) = Q' (z w)`. -/
theorem exists_matrix_of_mapsTo (Y : PolarizedPeriodMap D g ℓ V)
    (Y' : PolarizedPeriodMap D g' ℓ' V')
    (F : V →ₗ[ℝ] V') (hF : ∀ l ∈ Y.periodLattice, F l ∈ Y'.periodLattice)
    (hc : ∀ (c : 𝓞 E) (v : V), F (Y.scalarAction (algebraMap (𝓞 E) E c) v) =
      Y'.scalarAction (algebraMap (𝓞 E) E c) (F v)) :
    ∃ z : Matrix n n E, ∀ w, F (Y.periodMap w) = Y'.periodMap (Φ.matrixAction z w) := by
  -- a rational point goes to a rational point, as it is torsion modulo `Λ_0`
  have hrat (y : n → E) : ∃ y', F (Y.periodPoint y) = Y'.periodPoint y' := by
    obtain ⟨k, hk0, hk⟩ := NumberField.exists_nsmul_adeleQuotient_eq_zero (g.torsionClass y)
    have hmem : Y.periodPoint (k • y) ∈ Y.periodLattice := by
      rw [periodPoint_mem_latticeOver, map_nsmul, hk]
      exact AddSubgroup.zero_mem _
    obtain ⟨y'', -, hy''⟩ := mem_latticeOver.1 (hF _ hmem)
    refine ⟨(k : E)⁻¹ • y'', smul_right_injective V' (Nat.cast_ne_zero.2 hk0 : (k : ℝ) ≠ 0) ?_⟩
    simp only
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_nsmul, ← map_nsmul,
      ← hy'', ← Nat.cast_smul_eq_nsmul E, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hk0),
      one_smul]
  choose f hf using hrat
  have hf_add (a b : n → E) : f (a + b) = f a + f b := Y'.periodPoint_injective <| by
    rw [← hf, map_add, map_add, map_add, hf, hf]
  have hf_smul (c : 𝓞 E) (a : n → E) : f (c • a) = c • f a := Y'.periodPoint_injective <| by
    rw [← hf, ← algebraMap_smul E c a, ← scalarAction_periodPoint, hc, hf, scalarAction_periodPoint,
      algebraMap_smul]
  let f₀ : (n → E) →ₗ[𝓞 E] n → E := { toFun := f, map_add' := hf_add, map_smul' := hf_smul }
  let f₁ := f₀.extendScalarsOfIsLocalization (nonZeroDivisors (𝓞 E)) E
  refine ⟨LinearMap.toMatrix' f₁, fun w ↦ ?_⟩
  have h : F ∘ₗ Y.periodMap.toLinearMap = Y'.periodMap.toLinearMap ∘ₗ
      (Φ.matrixAction (LinearMap.toMatrix' f₁)).restrictScalars ℝ := by
    refine LinearMap.ext_on_range (CMType.span_range_vecEmbedding Φ) fun y ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_restrictScalars,
      CMType.matrixAction_vecEmbedding, LinearMap.toMatrix'_mulVec]
    rw [← periodPoint_apply, ← periodPoint_apply, hf]
    rfl
  exact LinearMap.congr_fun h w

end TauCeti.PolarizedPeriodMap

namespace TauCeti.CMType

variable {E : Type} [Field E] {Φ : CMType E} {φ₀ : Φ} {n : Type} [Fintype n]

/-- The period structure determines its matrix. -/
theorem periodStructure_injective {J J' : Matrix n n ℂ}
    (h : ∀ y, Φ.periodStructure φ₀ J y = Φ.periodStructure φ₀ J' y) : J = J' := by
  refine Matrix.ext_iff_mulVec.2 fun v ↦ ?_
  have h₀ := congrFun (h fun _ ↦ v) φ₀
  rw [periodStructure_apply_self, periodStructure_apply_self] at h₀
  exact smul_right_injective _ Complex.I_ne_zero h₀

end TauCeti.CMType

namespace TauCeti.PELData.ThetaFamily.Object.TorusModel

open SchemePointTopology

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {S : Scheme.{0}}
  {τ : S ⟶ Spec (.of (𝓞 E))} {X : D.ThetaFamily S τ}
  {O : Type} [CommRing O] [Algebra O ℂ] {x x' : X.Object (Spec (.of O))} {g g' : GL n 𝔸ᶠ[E]}
  {ℓ ℓ' : Matrix n n ℂ} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V']
  {Y : PolarizedPeriodMap D g ℓ V} {Y' : PolarizedPeriodMap D g' ℓ' V'} (m : x.TorusModel Y)
  (m' : x'.TorusModel Y') (ψ : x.datum.toOver ⟶ x'.datum.toOver) [IsMonHom ψ]

/-- The **linear lift** `F : V → V'` of a homomorphism `ψ` of the abelian schemes of objects with
models: the `ℂ`-linear map with `e' (F v) = ψ (e v)`. -/
noncomputable def liftHom : V →ₗ[ℂ] V' :=
  m.isUniformization.linearLift m'.isUniformization ψ

/-- The linear lift covers `ψ`: `e' (F v) = ψ (e v)`. -/
theorem expMap_liftHom_val (v : V) :
    (m'.expMap (m.liftHom m' ψ v)).toMul.val = (m.expMap v).toMul.val ≫ ψ.left := by
  rw [liftHom, IsUniformization.apply_linearLift, toMul_ofMul, map_val]

/-- The complex point of `x'` at `F w` is the image under `ψ` of the complex point of `x` at
`w`. -/
theorem complexPointFamily_liftHom (w : V) :
    complexPointFamily x m.expMap w ≫ ψ.left =
      complexPointFamily x' m'.expMap (m.liftHom m' ψ w) := by
  simp only [complexPointFamily, mapAlgHom_val, Category.assoc, expMap_liftHom_val]

/-- The linear lift maps the period lattice `Λ_0` into `Λ_0'`. -/
theorem liftHom_mem_periodLattice {l : V} (hl : l ∈ Y.periodLattice) :
    m.liftHom m' ψ l ∈ Y'.periodLattice := by
  have h := m.isUniformization.linearLift_mem_ker m'.isUniformization ψ (v := l)
    (by rw [m.ker_expMap]; exact hl)
  rw [m'.ker_expMap] at h
  exact h

/-- The linear lift of an `𝓞_E`-linear homomorphism commutes with multiplication by `𝓞_E`. -/
theorem liftHom_scalarAction
    (hψ : ∀ c, (x.datum.action c).asHom.hom.hom.hom ≫ ψ = ψ ≫ (x'.datum.action c).asHom.hom.hom.hom)
    (c : 𝓞 E) (v : V) :
    m.liftHom m' ψ (Y.scalarAction (algebraMap (𝓞 E) E c) v) =
      Y'.scalarAction (algebraMap (𝓞 E) E c) (m.liftHom m' ψ v) := by
  have h := m'.isUniformization.linearMap_ext
    (F := m.liftHom m' ψ ∘ₗ (Y.scalarAction (algebraMap (𝓞 E) E c)).toLinearMap)
    (G := (Y'.scalarAction (algebraMap (𝓞 E) E c)).toLinearMap ∘ₗ m.liftHom m' ψ) fun w ↦ by
      refine Additive.toMul.injective (Subtype.ext ?_)
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
      rw [expMap_liftHom_val, m.expMap_scalarAction, m'.expMap_scalarAction, expMap_liftHom_val,
        Category.assoc, Category.assoc, ← Over.comp_left, ← Over.comp_left, hψ]
  exact LinearMap.congr_fun h v

/-- **The Riemann forms under a homomorphism** (AS 6.2 (d)). If `ψ` pulls the class of the line
bundle of `x'` back to the `r`-th power of that of `x`, its linear lift `F` pulls the Riemann form
`E_B'` back to `r E_B`. -/
theorem riemannForm_liftHom {r : ℕ}
    (hcls : LineBundleClass.pullback ψ.left (LineBundleClass.mk x'.datum.lineBundle) =
      LineBundleClass.mk x.datum.lineBundle ^ r) (u v : V) :
    Y'.form.riemannForm (m.liftHom m' ψ u) (m.liftHom m' ψ v) = r * Y.form.riemannForm u v := by
  have := Y.finiteDimensional
  have := Y.discreteTopology_latticeOver (S := ⊥) bot_le
  have := Y.isZLattice_latticeOver (S := ⊥) bot_le
  let F := (m.liftHom m' ψ).toContinuousLinearMap
  have hF : Set.MapsTo F Y.periodLattice Y'.periodLattice :=
    fun _ hl ↦ m.liftHom_mem_periodLattice m' ψ hl
  set P := (InvertibleSheaf.pullback ψ.left).obj x'.datum.lineBundle
  obtain ⟨Φψ, hΦψ⟩ := (exists_isSectionLift_iff (f := ψ.left) (L := x'.datum.lineBundle)
    (L' := P)).2 (LineBundleClass.pullback_mk _ _).symm
  have hP := m'.hasThetaCoordinates.pullback_of_isSectionLift hΦψ F hF
    (fun w ↦ m.complexPointFamily_liftHom m' ψ w)
  have hT := m.hasThetaCoordinates.tensorPow r
  have hcls' : LineBundleClass.mk (TauCeti.tensorPow x.datum.lineBundle r) =
      LineBundleClass.mk P := by
    rw [LineBundleClass.mk_tensorPow, ← hcls, LineBundleClass.pullback_mk]
  obtain ⟨e₀⟩ := LineBundleClass.mk_eq_mk_iff.1 hcls'
  have hθ (z : V) : ∃ j, m.theta z j ≠ 0 :=
    m.hasThetaCoordinates.exists_ne_zero x.separatesPointsOver.iSup_nonvanishingLocus_eq_top z
  have hθ' (z : V') : ∃ j, m'.theta z j ≠ 0 :=
    m'.hasThetaCoordinates.exists_ne_zero x'.separatesPointsOver.iSup_nonvanishingLocus_eq_top z
  obtain ⟨hE, -, -⟩ := HasThetaCoordinates.exists_ne_zero_sumElim_exp_of_iso (k := O)
    (φ := fun z ↦ mapAlgHom (IsScalarTower.toAlgHom O O ℂ) (m.expMap z).toMul)
    (fun z ↦ m.isUniformization.isAnalyticFamilyAt z)
    (fun p z ↦ by rw [map_add, (m.expMap_eq_zero_iff p).2 p.property, add_zero])
    (eqToIso (InvertibleSheaf.tensorPow_obj _ _).symm ≪≫ e₀) hP (fun z ↦ hθ' _) hT
    (fun z ↦ (hθ z).imp fun _ hj ↦ pow_ne_zero _ hj)
  have h := LinearMap.congr_fun₂ hE u v
  rw [AppellHumbertData.riemannForm_pullback_apply] at h
  simp only [AppellHumbertData.riemannForm_eq_form_riemannForm, AppellHumbertData.form_nsmul,
    ContinuousLinearMap.riemannForm_nsmul, m.appellHumbertData_form, m'.appellHumbertData_form,
    LinearMap.smul_apply, nsmul_eq_mul] at h
  exact h

/-- **Homomorphisms of modelled objects are rational matrices** (AS 6.2 (d)). Let `ψ` be an
`𝓞_E`-linear homomorphism from the abelian scheme of `x` to that of `x'` that pulls the class of
the line bundle of `x'` back to the `r`-th power of that of `x`, `r ≠ 0`. Then for some
`z ∈ GL_n(E)`: `ψ (e (Q w)) = e' (Q' (z w))` for `w ∈ (E ⊗ ℝ)ⁿ`; `r` times the trace form
`Tr (ξ wᴴ β_Y y)` of `Y` is the trace form of `zᴴ β_Y' z`; and `φ₀(z) ℓ φ₀(z)⁻¹ = ℓ'`. -/
theorem exists_matrix_of_hom
    (hψ : ∀ c, (x.datum.action c).asHom.hom.hom.hom ≫ ψ =
      ψ ≫ (x'.datum.action c).asHom.hom.hom.hom)
    {r : ℕ} (hr : r ≠ 0)
    (hcls : LineBundleClass.pullback ψ.left (LineBundleClass.mk x'.datum.lineBundle) =
      LineBundleClass.mk x.datum.lineBundle ^ r) :
    ∃ z : GL n E,
      (∀ w, (m.expMap (Y.periodMap w)).toMul.val ≫ ψ.left =
        (m'.expMap (Y'.periodMap (Φ.matrixAction z w))).toMul.val) ∧
      (∀ y w : n → E, (r : ℚ) * Algebra.trace ℚ E (D.xi * (star w ⬝ᵥ Y.formMatrix *ᵥ y)) =
        Algebra.trace ℚ E (D.xi *
          (star w ⬝ᵥ ((z : Matrix n n E)ᴴ * Y'.formMatrix * (z : Matrix n n E)) *ᵥ y))) ∧
      ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) z) • ℓ = ℓ' := by
  set F := m.liftHom m' ψ
  obtain ⟨z, hz⟩ := Y.exists_matrix_of_mapsTo Y' (F.restrictScalars ℝ)
    (fun _ hl ↦ m.liftHom_mem_periodLattice m' ψ hl) (m.liftHom_scalarAction m' ψ hψ)
  have hz' (w : Φ → n → ℂ) : F (Y.periodMap w) = Y'.periodMap (Φ.matrixAction z w) := hz w
  -- the trace forms, from the Riemann forms on rational points
  have htr (y w : n → E) : (r : ℚ) * Algebra.trace ℚ E (D.xi * (star w ⬝ᵥ Y.formMatrix *ᵥ y)) =
      Algebra.trace ℚ E (D.xi * (star (z *ᵥ w) ⬝ᵥ Y'.formMatrix *ᵥ (z *ᵥ y))) := by
    have h := m.riemannForm_liftHom m' ψ hcls (Y.periodPoint y) (Y.periodPoint w)
    rw [PolarizedPeriodMap.periodPoint_apply, PolarizedPeriodMap.periodPoint_apply, hz', hz',
      CMType.matrixAction_vecEmbedding, CMType.matrixAction_vecEmbedding,
      Y'.riemannForm_periodMap_vecEmbedding, Y.riemannForm_periodMap_vecEmbedding] at h
    exact_mod_cast h.symm
  -- `z` is invertible, as `F` is injective: `r E_B` is nondegenerate
  have hker (a : n → E) (ha : z *ᵥ a = 0) : a = 0 := by
    refine Y.periodPoint_injective ?_
    rw [map_zero, PolarizedPeriodMap.periodPoint_apply]
    refine Y.hasPositiveRiemannForm.nondegenerate.1 _ fun v ↦ ?_
    have h := m.riemannForm_liftHom m' ψ hcls (Y.periodPoint a) v
    rw [PolarizedPeriodMap.periodPoint_apply, hz', CMType.matrixAction_vecEmbedding, ha,
      map_zero, map_zero, map_zero, LinearMap.zero_apply] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (Nat.cast_ne_zero.2 hr)
  have hinj : Function.Injective z.mulVec := fun a b hab ↦
    sub_eq_zero.1 (hker _ (by rw [mulVec_sub, hab, sub_self]))
  lift z to GL n E using Matrix.mulVec_injective_iff_isUnit.1 hinj
  refine ⟨z, fun w ↦ ?_, fun y w ↦ ?_, ?_⟩
  · rw [← hz', expMap_liftHom_val]
  · rw [htr, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  · -- `F` is complex linear, so `z` intertwines the period structures of `ℓ` and `ℓ'`
    have h := (Y.isPeriodMap.exists_restrictScalars_eq_iff Y'.isPeriodMap
      ((Φ.matrixAction z).restrictScalars ℝ)).1 ⟨F, LinearMap.ext fun v ↦ by
        obtain ⟨w, rfl⟩ := Y.periodMap.surjective v
        simp [hz']⟩
    refine CMType.periodStructure_injective (Φ := Φ) (φ₀ := φ₀) fun u ↦ ?_
    obtain ⟨w, rfl⟩ : ∃ w, Φ.matrixAction z w = u :=
      ⟨Φ.matrixAction (z : Matrix n n E)⁻¹ u, by
        rw [← CMType.matrixAction_mul_apply, ← Matrix.coe_units_inv, Units.mul_inv,
          CMType.matrixAction_one, LinearMap.id_apply]⟩
    rw [← CMType.matrixAction_periodStructure]
    exact h w

omit [IsMonHom ψ] in
/-- **Homomorphisms on torsion** (AS 6.2 (d)). Over a valuative arc, if `ψ` acts on periods by a
matrix `z` over `E`, it sends the section of the full level structure of `x` at the class
`[y]_g` of `y ∈ Eⁿ` to that of `x'` at `[z y]_g'`. -/
theorem fullStructure_torsionPoint_comp [IsDomain O] [ValuationRing O] [IsFractionRing O ℂ]
    {z : Matrix n n E}
    (hz : ∀ w, (m.expMap (Y.periodMap w)).toMul.val ≫ ψ.left =
      (m'.expMap (Y'.periodMap (Φ.matrixAction z w))).toMul.val) (y : n → E) :
    (m.fullStructure.torsionPoint (g.torsionClass y)).toMul ≫ ψ =
      (m'.fullStructure.torsionPoint (g'.torsionClass (z *ᵥ y))).toMul := by
  ext1
  rw [Over.comp_left, fullStructure_torsionPoint_left, fullStructure_torsionPoint_left,
    PolarizedPeriodMap.periodPoint_apply, PolarizedPeriodMap.periodPoint_apply, hz,
    CMType.matrixAction_vecEmbedding]

end TauCeti.PELData.ThetaFamily.Object.TorusModel
