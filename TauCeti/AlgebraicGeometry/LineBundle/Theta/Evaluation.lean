/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Coordinates
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Theta evaluation of sections

Let `θ` be a system of theta coordinates of type `D` along a family `φ : V → X(ℂ)` of complex
points of a scheme `X`, for sections `s i` of a sheaf of modules `M`, for instance a line bundle
(`TauCeti.AlgebraicGeometry.HasThetaCoordinates`). A choice, at each point `φ z`, of a
trivialization of `M` in which the sections `s i` have the values `θ z i` assigns a value at `z`
to every global section `t` of `M`: the *theta evaluation* of `t`, a function on `V`
(`TauCeti.AlgebraicGeometry.HasThetaCoordinates.thetaEval`). It is the quotient of `t` by the
coordinate sections, times `θ`: in any trivialization `Ψ` of `M` at `φ z`, the value of `t` times
`θ z i` is the theta evaluation of `t` at `z` times the value of `s i`. So at the points `z` where
some `θ z i` is nonzero, the value does not depend on the choice.

The theta evaluation is additive, and linear over the base ring `R` for points over `R`; it maps
the coordinate section `s i` to `θ_i`, hence the `R`-span of the coordinate sections to theta
functions of type `D`. For a line bundle it vanishes at `z` exactly when the section vanishes at
the point `φ z`, so on a reduced scheme, along a family of points that is dense, it is injective.
A lift of a morphism of schemes carries the theta evaluation along the image family to the theta
evaluation along the family, up to a nowhere vanishing function that does not depend on the
section; for a translation of a group scheme, this compares the theta evaluation of a translated
section with the translate of the theta evaluation.

## Main definitions

* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.thetaEval`: the theta evaluation `h.thetaEval t`
  of a section `t`, a function on `V`.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.thetaEvalHom`,
  `TauCeti.AlgebraicGeometry.HasThetaCoordinates.thetaEvalLinearMap`: the theta evaluation as an
  additive map, and as a linear map over the base ring for a family of points over that ring.

## Main results

* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.thetaEval_section`: the theta evaluation of the
  coordinate section `s i` is `θ_i`.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.thetaEval_mul_apply`: the theta evaluation is the
  quotient by the coordinate sections, times `θ`.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.thetaEval_sum_smul`,
  `TauCeti.AlgebraicGeometry.HasThetaCoordinates.matrix_sum`: theta evaluation and theta
  coordinates of complex linear combinations of the sections, over `Spec ℂ`.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.thetaEval_mem_thetaSpace`: the theta evaluation
  of a section in the span of the coordinate sections over the base ring is a theta function of
  type `D`.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.isHomogeneousCoordinates_thetaEval`,
  `TauCeti.AlgebraicGeometry.HasThetaCoordinates.hasThetaCoordinates_thetaEval`: the theta
  evaluations of any family of sections are homogeneous coordinates of the points `φ z`, and
  theta coordinates when they are theta functions.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.preimage_nonvanishingLocus_eq_top_iff_thetaEval`:
  for a line bundle, the point `φ z` lies in the locus where a section does not vanish exactly
  when its theta evaluation does not vanish at `z`.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.nonvanishingLocus_eq_bot_of_thetaEval_eq_zero`:
  a section whose theta evaluation along a dense family of points is zero vanishes everywhere.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.nonvanishingLocus_eq_of_thetaEval_eq`: sections
  with the same theta evaluation along a dense family of points have the same nonvanishing locus.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.thetaEval_injective`: on a reduced scheme, the
  theta evaluation of sections of a line bundle along a dense family of points is injective.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_thetaEval_apply_eq_mul`: compatibility
  with a lift of a morphism of schemes, up to a nowhere vanishing function.

## References

* D. Mumford, *Abelian Varieties*, §3, for theta functions as the sections of a line bundle on a
  complex torus.
* Compare `New.Variety.thetaEval` and `New.Variety.exists_theta_evaluation`
  (`Lib/Shimura/ArcExtension`, in the folder `grh` of https://github.com/lsernau/grh-lean, commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), cited for
  the theta evaluation of the sections of a line bundle with theta coordinates.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory

namespace TauCeti.AlgebraicGeometry.HasThetaCoordinates

variable {X X' : Scheme.{0}} {ι ι' : Type*} {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] {L : Submodule ℤ V} {L' : Submodule ℤ V'}
  {M : X.Modules} {s : ι → Γ(M, ⊤)} {φ : V → (Spec (.of ℂ) ⟶ X)}
  {D : AppellHumbertData L} {θ : V → ι → ℂ}

/-- **Theta evaluation of a section.** For theta coordinates `θ` along a family `φ` for the
sections `s`, the theta evaluation of a global section `t` of `M` is the function on `V` whose
value at `z` is the evaluation of `t` in the homogeneous coordinates `θ z` of the point `φ z`
(`AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.eval`): the value of `t` in a chosen
trivialization of `M` at `φ z` in which each `s i` has the value `θ z i`. When some `θ z i` is
nonzero, it does not depend on the choice
(`TauCeti.AlgebraicGeometry.HasThetaCoordinates.thetaEval_mul_apply`). -/
noncomputable def thetaEval (h : HasThetaCoordinates M s φ D θ) (t : Γ(M, ⊤)) (z : V) : ℂ :=
  (Scheme.ΓSpecIso (.of ℂ)).hom ((h.isHomogeneousCoordinates z).eval t)

/-- The theta evaluation at `z` is the evaluation in the homogeneous coordinates `θ z` of the point
`φ z`, read as a complex number. -/
theorem thetaEval_def (h : HasThetaCoordinates M s φ D θ) (t : Γ(M, ⊤)) (z : V) :
    h.thetaEval t z = (Scheme.ΓSpecIso (.of ℂ)).hom ((h.isHomogeneousCoordinates z).eval t) :=
  (rfl)

/-- The theta evaluation of the coordinate section `s i` is the theta coordinate `θ_i`. -/
@[simp]
theorem thetaEval_section (h : HasThetaCoordinates M s φ D θ) (i : ι) (z : V) :
    h.thetaEval (s i) z = θ z i := by
  rw [thetaEval_def, Scheme.Hom.IsHomogeneousCoordinates.eval_section, Iso.inv_hom_id_apply]

/-- The theta evaluation is additive in the section. -/
@[simp]
theorem thetaEval_add (h : HasThetaCoordinates M s φ D θ) (t t' : Γ(M, ⊤)) (z : V) :
    h.thetaEval (t + t') z = h.thetaEval t z + h.thetaEval t' z := by
  simp only [thetaEval_def, Scheme.Hom.IsHomogeneousCoordinates.eval_add, map_add]

/-- The theta evaluation of the zero section is zero. -/
@[simp]
theorem thetaEval_zero (h : HasThetaCoordinates M s φ D θ) (z : V) : h.thetaEval 0 z = 0 := by
  rw [thetaEval_def, Scheme.Hom.IsHomogeneousCoordinates.eval_zero, map_zero]

/-- The theta evaluation of the product of a section with a global function `r` on `X` is the
theta evaluation of the section times the value of `r` at the point `φ z`. -/
theorem thetaEval_smul (h : HasThetaCoordinates M s φ D θ) (r : Γ(X, ⊤)) (t : Γ(M, ⊤)) (z : V) :
    h.thetaEval (r • t) z =
      (Scheme.ΓSpecIso (.of ℂ)).hom ((φ z).appTop r) * h.thetaEval t z := by
  rw [thetaEval_def, thetaEval_def, Scheme.Hom.IsHomogeneousCoordinates.eval_smul, map_mul]

/-- The theta evaluation, as an additive map from the global sections of `M` to the functions on
`V`. -/
noncomputable def thetaEvalHom (h : HasThetaCoordinates M s φ D θ) : Γ(M, ⊤) →+ V → ℂ where
  toFun := h.thetaEval
  map_zero' := funext h.thetaEval_zero
  map_add' t t' := funext (h.thetaEval_add t t')

/-- The additive map of the theta evaluation is the theta evaluation. -/
@[simp]
theorem thetaEvalHom_apply (h : HasThetaCoordinates M s φ D θ) (t : Γ(M, ⊤)) :
    h.thetaEvalHom t = h.thetaEval t :=
  (rfl)

/-- **The theta evaluation is the quotient by the coordinate sections, times `θ`.** For every lift
`Ψ` of the point `φ z` to the structure sheaf, that is for every trivialization of `M` at `φ z`,
the theta evaluation of a section `t` at `z` times the value of the coordinate section `s i` is
`θ z i` times the value of `t`. So where `θ z i ≠ 0` the theta evaluation of `t` at `z` is
`θ z i` times the quotient of `t` by `s i` at the point `φ z`. -/
theorem thetaEval_mul_apply (h : HasThetaCoordinates M s φ D θ) {z : V}
    {Ψ : Γ(M, ⊤) → Γ(Spec (.of ℂ), ⊤)}
    (hΨ : (φ z).IsSectionLift M (𝟙_ (Spec (.of ℂ)).Modules) Ψ) (t : Γ(M, ⊤)) (i : ι) :
    h.thetaEval t z * (Scheme.ΓSpecIso (.of ℂ)).hom (Ψ (s i)) =
      θ z i * (Scheme.ΓSpecIso (.of ℂ)).hom (Ψ t) := by
  rw [thetaEval_def, ← map_mul, (h.isHomogeneousCoordinates z).eval_mul_apply hΨ, map_mul,
    Iso.inv_hom_id_apply]

/-- The theta evaluations at `z` of any family of sections are homogeneous coordinates of the point
`φ z` for that family. -/
theorem isHomogeneousCoordinates_thetaEval (h : HasThetaCoordinates M s φ D θ) (z : V)
    {κ : Type*} (t : κ → Γ(M, ⊤)) :
    (φ z).IsHomogeneousCoordinates M t fun j ↦
      (Scheme.ΓSpecIso (.of ℂ)).inv (h.thetaEval (t j) z) := by
  simp_rw [thetaEval_def, Iso.hom_inv_id_apply]
  exact (h.isHomogeneousCoordinates z).isHomogeneousCoordinates_eval t

/-- The theta evaluations of a family of sections, when they are theta functions of type `D`, are
theta coordinates of type `D` along the same family of points for that family of sections. -/
theorem hasThetaCoordinates_thetaEval (h : HasThetaCoordinates M s φ D θ) {κ : Type*}
    {t : κ → Γ(M, ⊤)} (ht : ∀ j, h.thetaEval (t j) ∈ D.thetaSpace) :
    HasThetaCoordinates M t φ D fun z j ↦ h.thetaEval (t j) z where
  mem_thetaSpace := ht
  isHomogeneousCoordinates z := h.isHomogeneousCoordinates_thetaEval z t

/-- **Theta evaluation and lifts of morphisms.** Let `Λ` be a lift of a morphism `g : X' ⟶ X` from
`M` to `M'`, let `φ'` be a family of points of `X'` with theta coordinates for sections of `M'`,
and `φ` a family of points of `X` with theta coordinates for sections of `M`, such that `g` maps
the point `φ' z` to the point `φ (ψ z)` for a map `ψ` of the parameters. Then there is a nowhere
vanishing function `c` with `h'.thetaEval (Λ t) z = c z * h.thetaEval t (ψ z)` for all sections
`t` of `M`. For a translation `g` of a group scheme and a translation `ψ` of the parameters, the
theta evaluation of the translated section `Λ t` is `c` times the translate of the theta
evaluation of `t`. -/
theorem exists_thetaEval_apply_eq_mul {g : X' ⟶ X} {M' : X'.Modules} {Λ : Γ(M, ⊤) → Γ(M', ⊤)}
    (hΛ : g.IsSectionLift M M' Λ) {s' : ι' → Γ(M', ⊤)} {φ' : V' → (Spec (.of ℂ) ⟶ X')}
    {D' : AppellHumbertData L'} {θ' : V' → ι' → ℂ}
    (h : HasThetaCoordinates M s φ D θ) (h' : HasThetaCoordinates M' s' φ' D' θ')
    (ψ : V' → V) (hψ : ∀ z, φ' z ≫ g = φ (ψ z)) :
    ∃ c : V' → ℂ, (∀ z, c z ≠ 0) ∧ ∀ t z, h'.thetaEval (Λ t) z = c z * h.thetaEval t (ψ z) := by
  choose u hu using fun z ↦ Scheme.Hom.IsHomogeneousCoordinates.exists_units_eval_apply_eq_mul hΛ
    (hψ z) (h.isHomogeneousCoordinates (ψ z)) (h'.isHomogeneousCoordinates z)
  refine ⟨fun z ↦ (Scheme.ΓSpecIso (.of ℂ)).hom (u z),
    fun z ↦ ((u z).isUnit.map (Scheme.ΓSpecIso (.of ℂ)).hom.hom).ne_zero, fun t z ↦ ?_⟩
  rw [thetaEval_def, hu, map_mul, thetaEval_def]

section Invertible

variable [SheafOfModules.isInvertible X M]

/-- The point `φ z` lies in the locus where a section `t` of a line bundle does not vanish exactly
when the theta evaluation of `t` does not vanish at `z`. -/
theorem preimage_nonvanishingLocus_eq_top_iff_thetaEval (h : HasThetaCoordinates M s φ D θ)
    (t : Γ(M, ⊤)) (z : V) : φ z ⁻¹ᵁ M.nonvanishingLocus t = ⊤ ↔ h.thetaEval t z ≠ 0 :=
  (h.isHomogeneousCoordinates_thetaEval z fun _ : Unit ↦ t).preimage_nonvanishingLocus_eq_top_iff ()

/-- A section of a line bundle whose theta evaluation along a dense family of complex points
vanishes identically vanishes at every point: it vanishes at a dense set of points, and the locus
where it does not vanish is open. -/
theorem nonvanishingLocus_eq_bot_of_thetaEval_eq_zero (h : HasThetaCoordinates M s φ D θ)
    (hφ : Dense (Set.range fun z ↦ φ z (IsLocalRing.closedPoint ℂ))) {t : Γ(M, ⊤)}
    (ht : h.thetaEval t = 0) : M.nonvanishingLocus t = ⊥ := by
  by_contra hne
  obtain ⟨_, hx, z, rfl⟩ := hφ.inter_open_nonempty _ (M.nonvanishingLocus t).isOpen
    ((M.nonvanishingLocus t).ne_bot_iff_nonempty.1 hne)
  exact (h.preimage_nonvanishingLocus_eq_top_iff_thetaEval t z).1
    (Scheme.preimage_eq_top_of_closedPoint_mem _ hx) (congrFun ht z)

/-- Two sections of a line bundle with the same theta evaluation along a dense family of complex
points have the same nonvanishing locus: their difference vanishes everywhere. -/
theorem nonvanishingLocus_eq_of_thetaEval_eq (h : HasThetaCoordinates M s φ D θ)
    (hφ : Dense (Set.range fun z ↦ φ z (IsLocalRing.closedPoint ℂ))) {t t' : Γ(M, ⊤)}
    (htt' : h.thetaEval t = h.thetaEval t') : M.nonvanishingLocus t = M.nonvanishingLocus t' := by
  -- if `u` and `u'` have the same theta evaluation, `u - u'` vanishes everywhere, so the locus of
  -- `u = u' + (u - u')` lies in that of `u'`
  have key {u u' : Γ(M, ⊤)} (huu' : h.thetaEval u = h.thetaEval u') :
      M.nonvanishingLocus u ≤ M.nonvanishingLocus u' := by
    have hsub : h.thetaEval (u - u') = 0 := by simpa [huu'] using map_sub h.thetaEvalHom u u'
    simpa [h.nonvanishingLocus_eq_bot_of_thetaEval_eq_zero hφ hsub] using
      M.nonvanishingLocus_add_le u' (u - u')
  exact (key htt').antisymm (key htt'.symm)

/-- **The theta evaluation is injective.** On a reduced scheme `X`, let `φ` be a family of complex
points whose images are dense in `X`, with theta coordinates for sections of a line bundle `M`.
Then a global section of `M` is determined by its theta evaluation: a section whose theta
evaluation vanishes identically vanishes at a dense set of points, so it is zero. -/
theorem thetaEval_injective [IsReduced X] (h : HasThetaCoordinates M s φ D θ)
    (hφ : Dense (Set.range fun z ↦ φ z (IsLocalRing.closedPoint ℂ))) :
    Function.Injective h.thetaEval :=
  (injective_iff_map_eq_zero h.thetaEvalHom).2 fun _ ht ↦
    (M.nonvanishingLocus_eq_bot_iff _).1 (h.nonvanishingLocus_eq_bot_of_thetaEval_eq_zero hφ ht)

end Invertible

section Base

variable {R : Type} [CommRing R] [Algebra R ℂ] [X.Over (Spec (.of R))]

/-- For a scheme `X` over a ring `R` and a point `φ z` of `X` over `R`, with respect to an algebra
structure of `ℂ` over `R`, the theta evaluation at `z` is linear over `R`. -/
theorem thetaEval_base_smul (h : HasThetaCoordinates M s φ D θ) {z : V}
    (hz : φ z ≫ X ↘ Spec (.of R) = Spec.algebraMap R ℂ) (r : R) (t : Γ(M, ⊤)) :
    h.thetaEval (r • t) z = algebraMap R ℂ r * h.thetaEval t z := by
  -- `hz` says that `φ z` is a morphism over `Spec R`
  have : (φ z).IsOver (Spec (.of R)) := ⟨hz⟩
  -- the image of `r` in the functions on `Spec ℂ` is `algebraMap R ℂ r`
  rw [Scheme.Modules.base_smul_globalSections, h.thetaEval_smul,
    Scheme.Hom.appTop_baseRingToGlobalSections, Scheme.Modules.baseRingToGlobalSections_Spec_apply,
    IsAffineOpen.algebraMap_Spec_obj]
  simp

/-- The theta evaluation along a family of points over a ring `R`, of a scheme over `R`, as an
`R`-linear map from the global sections of `M` to the functions on `V`. -/
noncomputable def thetaEvalLinearMap (h : HasThetaCoordinates M s φ D θ)
    (hφ : ∀ z, φ z ≫ X ↘ Spec (.of R) = Spec.algebraMap R ℂ) :
    Γ(M, ⊤) →ₗ[R] V → ℂ where
  __ := h.thetaEvalHom
  map_smul' r t := funext fun z ↦ by
    simpa [Algebra.smul_def] using h.thetaEval_base_smul (hφ z) r t

/-- The linear map of the theta evaluation is the theta evaluation. -/
@[simp]
theorem thetaEvalLinearMap_apply (h : HasThetaCoordinates M s φ D θ)
    (hφ : ∀ z, φ z ≫ X ↘ Spec (.of R) = Spec.algebraMap R ℂ)
    (t : Γ(M, ⊤)) : h.thetaEvalLinearMap hφ t = h.thetaEval t :=
  (rfl)

/-- **Theta evaluations of the span of the coordinate sections are theta functions.** Along a
family of points over a ring `R`, of a scheme over `R`, the theta evaluation of a section in the
`R`-span of the coordinate sections `s i` is a theta function of type `D`: it is a combination of
the theta coordinates `θ_i` with complex coefficients. -/
theorem thetaEval_mem_thetaSpace (h : HasThetaCoordinates M s φ D θ)
    (hφ : ∀ z, φ z ≫ X ↘ Spec (.of R) = Spec.algebraMap R ℂ)
    {t : Γ(M, ⊤)} (ht : t ∈ Submodule.span R (Set.range s)) : h.thetaEval t ∈ D.thetaSpace := by
  have hle : Submodule.span R (Set.range s) ≤
      (D.thetaSpace.restrictScalars R).comap (h.thetaEvalLinearMap hφ) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : h.thetaEval (s i) = fun z ↦ θ z i := funext (h.thetaEval_section i)
    simpa [hi] using h.mem_thetaSpace i
  exact hle ht

end Base

section Complex

variable [Fintype ι] {p : X ⟶ Spec (.of ℂ)}

/-- **Theta evaluation of a complex combination of the sections.** If `θ` are theta coordinates
for the sections `s i` along a family of complex points of a scheme over `Spec ℂ`, the theta
evaluation of `∑ i, μ i • s i` is `∑ i, μ i * θ w i`. -/
theorem thetaEval_sum_smul (h : HasThetaCoordinates M s φ D θ) (hφ : ∀ w, φ w ≫ p = 𝟙 _)
    (μ : ι → ℂ) (w : V) :
    h.thetaEval (∑ i, ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom (μ i) • s i) w =
      ∑ i, μ i * θ w i := by
  let _ : X.Over (Spec (.of ℂ)) := ⟨p⟩
  have hφ' (z : V) : φ z ≫ X ↘ Spec (.of ℂ) = Spec.algebraMap ℂ ℂ := by
    rw [Spec.algebraMap_self]
    exact hφ z
  have e (i : ι) : ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom (μ i) • s i = μ i • s i := by
    rw [Scheme.Modules.base_smul_globalSections, Scheme.Modules.baseRingToGlobalSections_apply]
    rfl
  simp_rw [e, ← h.thetaEvalLinearMap_apply hφ', map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, h.thetaEvalLinearMap_apply, h.thetaEval_section, smul_eq_mul]

/-- **Theta coordinates of complex linear combinations of sections.** If `θ` are theta coordinates
of type `D` for the sections `s i` along a family of complex points of a scheme over `Spec ℂ`,
then `∑ i, C a i * θ i` are theta coordinates of type `D` for the sections `∑ i, C a i • s i`, for
any complex matrix `C` with columns indexed by `ι`. -/
theorem matrix_sum (h : HasThetaCoordinates M s φ D θ) (hφ : ∀ w, φ w ≫ p = 𝟙 _) {κ : Type*}
    (C : Matrix κ ι ℂ) :
    HasThetaCoordinates M
      (fun a ↦ ∑ i, ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom (C a i) • s i) φ D
      fun w a ↦ ∑ i, C a i * θ w i := by
  let _ : X.Over (Spec (.of ℂ)) := ⟨p⟩
  have hφ' (z : V) : φ z ≫ X ↘ Spec (.of ℂ) = Spec.algebraMap ℂ ℂ := by
    rw [Spec.algebraMap_self]
    exact hφ z
  have := h.hasThetaCoordinates_thetaEval
    (t := fun a ↦ ∑ i, ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom (C a i) • s i) fun a ↦
      h.thetaEval_mem_thetaSpace hφ' (Submodule.sum_mem _ fun i _ ↦ by
        have e : ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom (C a i) • s i = C a i • s i := by
          rw [Scheme.Modules.base_smul_globalSections,
            Scheme.Modules.baseRingToGlobalSections_apply]
          rfl
        exact e ▸ Submodule.smul_mem _ (C a i) (Submodule.subset_span ⟨i, rfl⟩))
  simpa only [h.thetaEval_sum_smul hφ] using this

end Complex

end TauCeti.AlgebraicGeometry.HasThetaCoordinates
