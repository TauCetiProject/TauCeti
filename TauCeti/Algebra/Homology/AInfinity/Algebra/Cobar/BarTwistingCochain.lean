/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.DG
public import TauCeti.Algebra.Homology.DG.Coalgebra.Cobar.TwistingCochain
public import TauCeti.LinearAlgebra.TensorCoalgebra.Cofree
public import TauCeti.LinearAlgebra.TensorCoalgebra.GradedCoalgHom
public import TauCeti.LinearAlgebra.TensorCoalgebra.Grading

/-!
# Twisting cochains as DG coalgebra maps into the bar construction

Let `(C, Δ, d_C)` be a noncounital differential graded coalgebra whose coproduct is conilpotent,
for instance the coaugmentation coideal of a coaugmented conilpotent DG coalgebra, and let `D` be a
nonunital differential graded algebra. Its bar construction `B D = Tᶜ(sD)` is the reduced tensor
coalgebra on the suspension of `D`, with the bar differential `b` of `D` regarded as an `A∞`
algebra with `m₁ = d`, `m₂` the product and no higher operations
(`TauCeti.AInfinityAlgebra.isNonCounitalDGCoalgebra_bar`).

This file proves the **bar side of the bar–cobar adjunction**: DG coalgebra maps `C ⟶ B D`, that
is degree-zero linear maps `F` with `Δ_{B D} ∘ F = (F ⊗ F) ∘ Δ` and `b ∘ F = F ∘ d_C`, correspond
bijectively to twisting cochains `τ : C ⟶ D` in the sense of `TauCeti.IsTwistingCochain`
(`TauCeti.IsNonCounitalDGCoalgebra.barTwistingCochainEquiv`). The map `F` goes to
`τ = σ ∘ π ∘ F`, where `π : B D ⟶ D` projects onto single letters and `σ : x ↦ (-1) ^ |x| x` is the
Koszul twist of `D`; conversely `τ` goes to the cofree lift of `σ ∘ τ`
(`LinearMap.IsConilpotent.cofreeLift`). The sign `σ` is the one relating the suspended product
`m₂` to the Koszul sign in the quadratic term of the twisting equation, exactly as in
`TauCeti.AInfinityAlgebra.homTwistingCochainEquiv`, which is the case `C = Tᶜ(sA)`.

The coalgebra maps `C ⟶ Tᶜ(sD)` are the cofree lifts of their letter components, by the cofree
property of the reduced tensor coalgebra. Such a lift has degree zero exactly when its letter
component has (`TauCeti.ReducedTensorWords.isHomogeneous_iff_isHomogeneous_letter_comp`), and it
intertwines `d_C` with `b` exactly when it does so after projecting onto letters
(`TauCeti.ReducedTensorWords.comp_eq_comp_iff_letter_comp_eq`). On letters, `π ∘ b ∘ F` is
`d ∘ π ∘ F` plus the product of the two halves of each cut of `Δ`, so the letter equation is the
twisting equation after applying `σ`.

When `D` is unital, composing with the cobar universal property
`TauCeti.IsNonCounitalDGCoalgebra.cobarTwistingCochainEquiv` gives the bar–cobar adjunction
bijection `Hom_{DGAlg}(Ω C, D) ≃ Tw(C, D) ≃ Hom_{DGCoalg}(C, B D)`
(`TauCeti.IsNonCounitalDGCoalgebra.cobarHomEquivBarHom`). The bar correspondence is natural in
the coalgebra and in the algebra, as is the cobar one. Everything holds over an arbitrary
commutative ring: conilpotence of `Δ` is the only finiteness hypothesis.

## Main definitions

* `TauCeti.IsNonCounitalDGCoalgebra.barTwistingCochainEquiv`: DG coalgebra maps into the bar
  construction are the twisting cochains.
* `TauCeti.IsNonCounitalDGCoalgebra.cobarHomEquivBarHom`: DG algebra maps out of the cobar
  construction are the DG coalgebra maps into the bar construction.

## Main results

* `TauCeti.IsNonUnitalDGAlgebra.isHomogeneous_koszulTwist_comp_iff`: `σ ∘ g` raises the degree
  of `D` by one exactly when `g` has degree zero into the suspended grading.
* `TauCeti.IsNonCounitalDGCoalgebra.isTwistingCochain_koszulTwist_comp_letter_comp_iff`: a degree
  zero coalgebra map into the bar construction intertwines the differentials exactly when the
  Koszul twist of its letter component is a twisting cochain.
* `TauCeti.IsNonCounitalDGCoalgebra.barTwistingCochainEquiv_symm_comp` and
  `TauCeti.IsNonCounitalDGCoalgebra.map_comp_barTwistingCochainEquiv_symm`: naturality in the
  coalgebra and in the algebra.
* `TauCeti.IsNonCounitalDGCoalgebra.cobarHomEquivBarHom_comp_cobarMap` and
  `TauCeti.IsNonCounitalDGCoalgebra.cobarHomEquivBarHom_comp`: naturality of the bar–cobar
  adjunction bijection in the coalgebra and in the algebra.

## References

* J.-L. Loday and B. Vallette, *Algebraic Operads*, Grundlehren der mathematischen Wissenschaften
  346, Springer (2012), Section 2.2, Proposition 2.2.6, for the bar–cobar adjunction through
  twisting morphisms.
* B. Keller, *A-infinity algebras, modules and functor categories*, Contemporary Mathematics 406
  (2006), Section 4.
-/

public section

open scoped TensorProduct

namespace TauCeti.IsNonCounitalDGCoalgebra

open ReducedTensorWords

universe uR uC uC' uD uE uA uB uM

section NonUnital

variable {R : Type uR} {C : Type uC} {D : Type uD} [CommRing R] [AddCommGroup C] [Module R C]
  [NonUnitalRing D] [Module R D] [IsScalarTower R D D] [SMulCommClass R D D]
  {G : InternalGrading R C ℤ} {Δ : C →ₗ[R] C ⊗[R] C} {dC : C →ₗ[R] C}
  {𝒟 : ℤ → Submodule R D} [SetLike.GradedMul 𝒟] [DirectSum.Decomposition 𝒟] {d : D →ₗ[R] D}

/-- On letters, the bar differential after a coalgebra map `F` is the differential of the letter
component plus the product of the letter components of the two halves of each cut, the left one
twisted. -/
private theorem letter_barDifferential_apply (hD : IsNonUnitalDGAlgebra 𝒟 d)
    {F : C →ₗ[R] ReducedTensorWords R D}
    (hF : deconcatenation R D ∘ₗ F = TensorProduct.map F F ∘ₗ Δ) (c : C) :
    letter R D (hD.toAInfinityAlgebra.barDifferential (F c)) =
      d (letter R D (F c)) + LinearMap.mul' R D (TensorProduct.map
        ((InternalGrading.ofDecomposition 𝒟).koszulTwist 1 ∘ₗ letter R D ∘ₗ F)
        (letter R D ∘ₗ F) (Δ c)) := by
  rw [← LinearMap.comp_apply (letter R D), AInfinityAlgebra.letter_comp_barDifferential,
    IsNonUnitalDGAlgebra.toAInfinityAlgebra_taylor]
  have hFc : deconcatenation R D (F c) = TensorProduct.map F F (Δ c) := LinearMap.congr_fun hF c
  simp only [LinearMap.add_apply, LinearMap.comp_apply, hFc, TensorProduct.map_map,
    LinearMap.comp_assoc]

/-- The Koszul twist of the twisting-cochain expression of `σ ∘ π ∘ F` is minus the defect of the
letter equation `π ∘ b ∘ F = π ∘ F ∘ d_C`. -/
private theorem koszulTwist_twistingSum (hD : IsNonUnitalDGAlgebra 𝒟 d)
    {F : C →ₗ[R] ReducedTensorWords R D}
    (hF : deconcatenation R D ∘ₗ F = TensorProduct.map F F ∘ₗ Δ)
    (hg : LinearMap.IsHomogeneous
      ((InternalGrading.ofDecomposition 𝒟).koszulTwist 1 ∘ₗ letter R D ∘ₗ F) G.piece 𝒟 1)
    (c : C) :
    (InternalGrading.ofDecomposition 𝒟).koszulTwist 1
        (d (((InternalGrading.ofDecomposition 𝒟).koszulTwist 1 ∘ₗ letter R D ∘ₗ F) c) +
          ((InternalGrading.ofDecomposition 𝒟).koszulTwist 1 ∘ₗ letter R D ∘ₗ F) (dC c) +
          LinearMap.mul' R D (TensorProduct.map
            (((InternalGrading.ofDecomposition 𝒟).koszulTwist 1 ∘ₗ letter R D ∘ₗ F) ∘ₗ
              G.koszulTwist 1)
            ((InternalGrading.ofDecomposition 𝒟).koszulTwist 1 ∘ₗ letter R D ∘ₗ F) (Δ c))) =
      letter R D (F (dC c)) - letter R D (hD.toAInfinityAlgebra.barDifferential (F c)) := by
  set σ := (InternalGrading.ofDecomposition 𝒟).koszulTwist 1
  -- The letter component raises the degree by one, so it anticommutes with the Koszul twists.
  have hgσ (x : C) : letter R D (F (G.koszulTwist 1 x)) = -σ (letter R D (F x)) := by
    have hπ : LinearMap.IsHomogeneous (letter R D ∘ₗ F) G.piece 𝒟 1 := by
      simpa only [σ, add_zero, InternalGrading.koszulTwist_comp_koszulTwist_comp] using
        (InternalGrading.isHomogeneous_koszulTwist_ofDecomposition 𝒟 1).comp hg
    have h := LinearMap.IsHomogeneous.koszulTwist_apply (H := InternalGrading.ofDecomposition 𝒟)
      (LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by
        simpa only [InternalGrading.ofDecomposition_piece] using hπ.map_mem hx) 1 x
    simp only [mul_one, Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_one_smul, LinearMap.comp_apply] at h
    rw [h, neg_neg]
  have hq (w : C ⊗[R] C) : σ (LinearMap.mul' R D (TensorProduct.map
      ((σ ∘ₗ letter R D ∘ₗ F) ∘ₗ G.koszulTwist 1) (σ ∘ₗ letter R D ∘ₗ F) w)) =
        -LinearMap.mul' R D (TensorProduct.map (σ ∘ₗ letter R D ∘ₗ F) (letter R D ∘ₗ F) w) := by
    induction w using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.mul'_apply, σ,
        InternalGrading.koszulTwist_ofDecomposition_mul, InternalGrading.koszulTwist_koszulTwist]
      rw [hgσ, neg_mul]
    | add x y hx hy => simp only [map_add, hx, hy, neg_add]
  rw [letter_barDifferential_apply hD hF, map_add, map_add, hq]
  simp only [σ, LinearMap.comp_apply, hD.koszulTwist_one_map,
    InternalGrading.koszulTwist_koszulTwist]
  abel

/-- `σ ∘ g` raises the degree of `D` by one exactly when `g` has degree zero into the suspended
grading of `D`, for any grading `ℳ` of the source. -/
theorem _root_.TauCeti.IsNonUnitalDGAlgebra.isHomogeneous_koszulTwist_comp_iff
    (hD : IsNonUnitalDGAlgebra 𝒟 d) {M : Type uM} [AddCommMonoid M] [Module R M]
    {ℳ : ℤ → Submodule R M} (g : M →ₗ[R] D) :
    LinearMap.IsHomogeneous ((InternalGrading.ofDecomposition 𝒟).koszulTwist 1 ∘ₗ g) ℳ 𝒟 1 ↔
      LinearMap.IsHomogeneous g ℳ (hD.toAInfinityAlgebra.grading.shift 1).piece 0 := by
  have hσ {x : D} {k : ℤ} : (InternalGrading.ofDecomposition 𝒟).koszulTwist 1 x ∈ 𝒟 k ↔ x ∈ 𝒟 k :=
    ⟨fun h ↦ by simpa using InternalGrading.koszulTwist_mem_ofDecomposition 𝒟 h 1,
      fun h ↦ InternalGrading.koszulTwist_mem_ofDecomposition 𝒟 h 1⟩
  simp only [LinearMap.isHomogeneous_def, InternalGrading.shift_piece,
    IsNonUnitalDGAlgebra.toAInfinityAlgebra_grading, InternalGrading.ofDecomposition_piece,
    LinearMap.comp_apply, add_zero, hσ]

/-- A coalgebra map `F : C ⟶ Tᶜ(sD)` has degree zero exactly when `σ ∘ π ∘ F` raises the degree
by one. -/
private theorem isHomogeneous_iff (hC : IsNonCounitalDGCoalgebra G Δ dC)
    (hD : IsNonUnitalDGAlgebra 𝒟 d) {F : C →ₗ[R] ReducedTensorWords R D}
    (hF : deconcatenation R D ∘ₗ F = TensorProduct.map F F ∘ₗ Δ) :
    LinearMap.IsHomogeneous F G.piece (grading (hD.toAInfinityAlgebra.grading.shift 1)).piece 0 ↔
      LinearMap.IsHomogeneous
        ((InternalGrading.ofDecomposition 𝒟).koszulTwist 1 ∘ₗ letter R D ∘ₗ F) G.piece 𝒟 1 := by
  rw [grading_piece, isHomogeneous_iff_isHomogeneous_letter_comp hC.isHomogeneous_comul hF,
    hD.isHomogeneous_koszulTwist_comp_iff]

/-- **A degree-zero coalgebra map into the bar construction is a DG coalgebra map exactly when
the Koszul twist of its letter component is a twisting cochain.** -/
theorem isTwistingCochain_koszulTwist_comp_letter_comp_iff (hC : IsNonCounitalDGCoalgebra G Δ dC)
    (hD : IsNonUnitalDGAlgebra 𝒟 d) {F : C →ₗ[R] ReducedTensorWords R D}
    (hF₀ : LinearMap.IsHomogeneous F G.piece
      (grading (hD.toAInfinityAlgebra.grading.shift 1)).piece 0)
    (hF : deconcatenation R D ∘ₗ F = TensorProduct.map F F ∘ₗ Δ) :
    IsTwistingCochain G Δ dC 𝒟 d
        ((InternalGrading.ofDecomposition 𝒟).koszulTwist 1 ∘ₗ letter R D ∘ₗ F) ↔
      hD.toAInfinityAlgebra.barDifferential ∘ₗ F = F ∘ₗ dC := by
  have hg := (isHomogeneous_iff hC hD hF).1 hF₀
  have key := koszulTwist_twistingSum (dC := dC) hD hF hg
  -- A map of degree zero commutes with the Koszul twists.
  have hτ : ReducedTensorWords.map (R := R)
      ((hD.toAInfinityAlgebra.grading.shift 1).koszulTwist 1) ∘ₗ F = F ∘ₗ G.koszulTwist 1 :=
    LinearMap.ext fun c ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← koszulTwist_grading]
      exact hF₀.koszulTwist_apply_zero 1 c
  rw [comp_eq_comp_iff_letter_comp_eq hF hτ hC.comul_differential
    hD.toAInfinityAlgebra.isGradedCoderivation_barDifferential]
  constructor
  · refine fun hτ ↦ LinearMap.ext fun c ↦ ?_
    have hc := key c
    rw [hτ.equation c, map_zero, eq_comm, sub_eq_zero] at hc
    exact hc.symm
  · refine fun h ↦ ⟨hg, fun c ↦ ?_⟩
    have hl : letter R D (hD.toAInfinityAlgebra.barDifferential (F c)) = letter R D (F (dC c)) := by
      simpa only [LinearMap.comp_apply] using LinearMap.congr_fun h c
    have hc := congrArg ((InternalGrading.ofDecomposition 𝒟).koszulTwist 1) (key c)
    rwa [InternalGrading.koszulTwist_koszulTwist, hl, sub_self, map_zero] at hc

/-- **The bar side of the bar–cobar adjunction**: for a noncounital DG coalgebra `C` with
conilpotent coproduct and a nonunital DG algebra `D`, DG coalgebra maps `F : C ⟶ Tᶜ(sD)` into the
bar construction of `D` correspond bijectively to twisting cochains `C ⟶ D`. The forward map
sends `F` to `σ ∘ π ∘ F`, the Koszul twist of its letter component; the inverse sends `τ` to the
cofree lift of `σ ∘ τ`. -/
noncomputable def barTwistingCochainEquiv (hC : IsNonCounitalDGCoalgebra G Δ dC)
    (hΔ : Δ.IsConilpotent) (hD : IsNonUnitalDGAlgebra 𝒟 d) :
    {F : C →ₗ[R] ReducedTensorWords R D //
      LinearMap.IsHomogeneous F G.piece (grading (hD.toAInfinityAlgebra.grading.shift 1)).piece 0 ∧
        deconcatenation R D ∘ₗ F = TensorProduct.map F F ∘ₗ Δ ∧
          hD.toAInfinityAlgebra.barDifferential ∘ₗ F = F ∘ₗ dC} ≃
      {τ : C →ₗ[R] D // IsTwistingCochain G Δ dC 𝒟 d τ} where
  toFun F := ⟨(InternalGrading.ofDecomposition 𝒟).koszulTwist 1 ∘ₗ letter R D ∘ₗ F.val,
    (isTwistingCochain_koszulTwist_comp_letter_comp_iff hC hD F.property.1 F.property.2.1).2
      F.property.2.2⟩
  invFun τ :=
    have hF := hΔ.deconcatenation_comp_cofreeLift
      ((InternalGrading.ofDecomposition 𝒟).koszulTwist 1 ∘ₗ τ.val) hC.coassoc
    have hτ : (InternalGrading.ofDecomposition 𝒟).koszulTwist 1 ∘ₗ letter R D ∘ₗ
        hΔ.cofreeLift ((InternalGrading.ofDecomposition 𝒟).koszulTwist 1 ∘ₗ τ.val) = τ.val := by
      rw [LinearMap.IsConilpotent.letter_comp_cofreeLift,
        InternalGrading.koszulTwist_comp_koszulTwist_comp]
    have hF₀ := (isHomogeneous_iff hC hD hF).2 (by rw [hτ]; exact τ.property.isHomogeneous)
    ⟨hΔ.cofreeLift ((InternalGrading.ofDecomposition 𝒟).koszulTwist 1 ∘ₗ τ.val), hF₀, hF,
      (isTwistingCochain_koszulTwist_comp_letter_comp_iff hC hD hF₀ hF).1
        (by rw [hτ]; exact τ.property)⟩
  left_inv F := Subtype.ext <| by
    simp only [InternalGrading.koszulTwist_comp_koszulTwist_comp]
    exact (hΔ.eq_cofreeLift F.property.2.1).symm
  right_inv τ := Subtype.ext <| by
    simp only [LinearMap.IsConilpotent.letter_comp_cofreeLift,
      InternalGrading.koszulTwist_comp_koszulTwist_comp]

variable (hC : IsNonCounitalDGCoalgebra G Δ dC) (hΔ : Δ.IsConilpotent)
  (hD : IsNonUnitalDGAlgebra 𝒟 d)

/-- The twisting cochain of a DG coalgebra map into the bar construction is the Koszul twist of
its letter component. -/
@[simp]
theorem barTwistingCochainEquiv_apply
    (F : {F : C →ₗ[R] ReducedTensorWords R D //
      LinearMap.IsHomogeneous F G.piece (grading (hD.toAInfinityAlgebra.grading.shift 1)).piece 0 ∧
        deconcatenation R D ∘ₗ F = TensorProduct.map F F ∘ₗ Δ ∧
          hD.toAInfinityAlgebra.barDifferential ∘ₗ F = F ∘ₗ dC}) (c : C) :
    (hC.barTwistingCochainEquiv hΔ hD F).val c =
      (InternalGrading.ofDecomposition 𝒟).koszulTwist 1 (letter R D (F.val c)) := (rfl)

/-- The DG coalgebra map of a twisting cochain `τ` is the cofree lift of `σ ∘ τ`. -/
@[simp]
theorem barTwistingCochainEquiv_symm_apply (τ : {τ : C →ₗ[R] D // IsTwistingCochain G Δ dC 𝒟 d τ}) :
    ((hC.barTwistingCochainEquiv hΔ hD).symm τ).val =
      hΔ.cofreeLift ((InternalGrading.ofDecomposition 𝒟).koszulTwist 1 ∘ₗ τ.val) := (rfl)

/-- **Naturality in the coalgebra.** Pulling a twisting cochain back along a degree-zero map
`g : C' ⟶ C` intertwining coproducts and differentials precomposes its DG coalgebra map with
`g`. -/
theorem barTwistingCochainEquiv_symm_comp {C' : Type uC'} [AddCommGroup C'] [Module R C']
    {G' : InternalGrading R C' ℤ} {Δ' : C' →ₗ[R] C' ⊗[R] C'} {dC' : C' →ₗ[R] C'}
    (hC' : IsNonCounitalDGCoalgebra G' Δ' dC') (hΔ' : Δ'.IsConilpotent)
    (τ : {τ : C →ₗ[R] D // IsTwistingCochain G Δ dC 𝒟 d τ}) (g : C' →ₗ[R] C)
    (hg_hom : LinearMap.IsHomogeneous g G'.piece G.piece 0)
    (hg_comul : Δ ∘ₗ g = TensorProduct.map g g ∘ₗ Δ') (hg_d : dC ∘ₗ g = g ∘ₗ dC') :
    ((hC'.barTwistingCochainEquiv hΔ' hD).symm
        ⟨τ.val ∘ₗ g, τ.property.comap hg_hom hg_comul hg_d⟩).val =
      ((hC.barTwistingCochainEquiv hΔ hD).symm τ).val ∘ₗ g := by
  simp only [barTwistingCochainEquiv_symm_apply, hΔ.cofreeLift_comp _ hΔ' hg_comul,
    LinearMap.comp_assoc]

/-- **Naturality in the algebra.** Pushing a twisting cochain forward along a nonunital DG algebra
morphism `ψ : D ⟶ E` applies `ψ` letterwise to its DG coalgebra map. -/
theorem map_comp_barTwistingCochainEquiv_symm {E : Type uE} [NonUnitalRing E] [Module R E]
    [IsScalarTower R E E] [SMulCommClass R E E] {ℰ : ℤ → Submodule R E} [SetLike.GradedMul ℰ]
    [DirectSum.Decomposition ℰ] {dE : E →ₗ[R] E} {hE : IsNonUnitalDGAlgebra ℰ dE}
    (ψ : NonUnitalDGAlgHom hD hE) (τ : {τ : C →ₗ[R] D // IsTwistingCochain G Δ dC 𝒟 d τ}) :
    ReducedTensorWords.map R (ψ : D →ₗ[R] E) ∘ₗ ((hC.barTwistingCochainEquiv hΔ hD).symm τ).val =
      ((hC.barTwistingCochainEquiv hΔ hE).symm
        ⟨(ψ : D →ₗ[R] E) ∘ₗ τ.val, τ.property.map ψ ψ.map_d⟩).val := by
  -- `ψ` preserves degrees, so it commutes with the Koszul twists.
  have hψ : (ψ : D →ₗ[R] E) ∘ₗ (InternalGrading.ofDecomposition 𝒟).koszulTwist 1 =
      (InternalGrading.ofDecomposition ℰ).koszulTwist 1 ∘ₗ (ψ : D →ₗ[R] E) :=
    LinearMap.ext fun a ↦ (LinearMap.IsHomogeneous.koszulTwist_apply_zero
      (G := InternalGrading.ofDecomposition 𝒟) (H := InternalGrading.ofDecomposition ℰ)
      (f := (ψ : D →ₗ[R] E)) (LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by
        rw [InternalGrading.ofDecomposition_piece] at hx ⊢
        simpa only [add_zero, LinearMap.coe_ofClass] using GradedFunLike.map_mem ψ hx) 1 a).symm
  simp only [barTwistingCochainEquiv_symm_apply, hΔ.map_comp_cofreeLift, ← LinearMap.comp_assoc,
    hψ]

end NonUnital

section Unital

variable {R : Type uR} {C : Type uC} {A : Type uA} [CommRing R] [AddCommGroup C] [Module R C]
  [Ring A] [Algebra R A] {G : InternalGrading R C ℤ} {Δ : C →ₗ[R] C ⊗[R] C} {dC : C →ₗ[R] C}
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A}
  (hC : IsNonCounitalDGCoalgebra G Δ dC) (hΔ : Δ.IsConilpotent) (hA : IsDGAlgebra 𝒜 dA)

/-- **The bar–cobar adjunction**: for a noncounital DG coalgebra `C` with conilpotent coproduct
and a DG algebra `A`, DG algebra maps `Ω C ⟶ A` out of the cobar construction correspond
bijectively to DG coalgebra maps `C ⟶ Tᶜ(sA)` into the bar construction, both being the twisting
cochains `C ⟶ A`. -/
noncomputable def cobarHomEquivBarHom :
    DGAlgHom hC.isDGAlgebra_cobarDifferential hA ≃
      {F : C →ₗ[R] ReducedTensorWords R A //
        LinearMap.IsHomogeneous F G.piece
          (grading (hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.grading.shift 1)).piece 0 ∧
          deconcatenation R A ∘ₗ F = TensorProduct.map F F ∘ₗ Δ ∧
            hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.barDifferential ∘ₗ F = F ∘ₗ dC} :=
  (hC.cobarTwistingCochainEquiv hA).trans
    (hC.barTwistingCochainEquiv hΔ hA.toIsNonUnitalDGAlgebra).symm

/-- The letter component of the DG coalgebra map of `φ : Ω C ⟶ A` sends `c` to
`-σ (φ (s⁻¹ c))`. -/
@[simp]
theorem letter_cobarHomEquivBarHom_apply (φ : DGAlgHom hC.isDGAlgebra_cobarDifferential hA)
    (c : C) :
    letter R A ((hC.cobarHomEquivBarHom hΔ hA φ).val c) =
      -(InternalGrading.ofDecomposition 𝒜).koszulTwist 1 (φ (TensorAlgebra.ι R c)) := by
  rw [cobarHomEquivBarHom, Equiv.trans_apply, barTwistingCochainEquiv_symm_apply,
    LinearMap.IsConilpotent.letter_cofreeLift, LinearMap.comp_apply,
    cobarTwistingCochainEquiv_apply, map_neg]

/-- The DG algebra map of a DG coalgebra map `F : C ⟶ Tᶜ(sA)` sends `s⁻¹ c` to `-σ (π (F c))`. -/
@[simp]
theorem cobarHomEquivBarHom_symm_apply_ι
    (F : {F : C →ₗ[R] ReducedTensorWords R A //
      LinearMap.IsHomogeneous F G.piece
        (grading (hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.grading.shift 1)).piece 0 ∧
        deconcatenation R A ∘ₗ F = TensorProduct.map F F ∘ₗ Δ ∧
          hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra.barDifferential ∘ₗ F = F ∘ₗ dC})
    (c : C) :
    (hC.cobarHomEquivBarHom hΔ hA).symm F (TensorAlgebra.ι R c) =
      -(InternalGrading.ofDecomposition 𝒜).koszulTwist 1 (letter R A (F.val c)) := by
  rw [cobarHomEquivBarHom, Equiv.symm_trans_apply, Equiv.symm_symm,
    cobarTwistingCochainEquiv_symm_apply_ι, barTwistingCochainEquiv_apply]

/-- **Naturality in the coalgebra.** Precomposing `φ : Ω C ⟶ A` with the cobar map of a
degree-zero map `g : C' ⟶ C` intertwining coproducts and differentials precomposes its DG
coalgebra map with `g`. -/
theorem cobarHomEquivBarHom_comp_cobarMap {C' : Type uC'} [AddCommGroup C'] [Module R C']
    {G' : InternalGrading R C' ℤ} {Δ' : C' →ₗ[R] C' ⊗[R] C'} {dC' : C' →ₗ[R] C'}
    (hC' : IsNonCounitalDGCoalgebra G' Δ' dC') (hΔ' : Δ'.IsConilpotent)
    (φ : DGAlgHom hC.isDGAlgebra_cobarDifferential hA) (g : C' →ₗ[R] C)
    (hg_hom : LinearMap.IsHomogeneous g G'.piece G.piece 0)
    (hg_comul : Δ ∘ₗ g = TensorProduct.map g g ∘ₗ Δ') (hg_d : dC ∘ₗ g = g ∘ₗ dC') :
    (hC'.cobarHomEquivBarHom hΔ' hA (φ.comp (hC'.cobarMap hC g hg_hom hg_comul hg_d))).val =
      (hC.cobarHomEquivBarHom hΔ hA φ).val ∘ₗ g := by
  simp only [cobarHomEquivBarHom, Equiv.trans_apply]
  rw [← barTwistingCochainEquiv_symm_comp hC hΔ hA.toIsNonUnitalDGAlgebra hC' hΔ' _ g hg_hom
    hg_comul hg_d]
  congr 2
  exact Subtype.ext (cobarTwistingCochainEquiv_comp_cobarMap hC hA hC' φ g hg_hom hg_comul hg_d)

/-- **Naturality in the algebra.** Postcomposing `φ : Ω C ⟶ A` with a DG algebra map
`ψ : A ⟶ B` applies `ψ` letterwise to its DG coalgebra map. -/
theorem cobarHomEquivBarHom_comp {B : Type uB} [Ring B] [Algebra R B] {ℬ : ℤ → Submodule R B}
    [GradedAlgebra ℬ] {dB : B →ₗ[R] B} {hB : IsDGAlgebra ℬ dB} (ψ : DGAlgHom hA hB)
    (φ : DGAlgHom hC.isDGAlgebra_cobarDifferential hA) :
    (hC.cobarHomEquivBarHom hΔ hB (ψ.comp φ)).val =
      ReducedTensorWords.map R (ψ : A →ₗ[R] B) ∘ₗ (hC.cobarHomEquivBarHom hΔ hA φ).val := by
  have hψ : (ψ.toNonUnitalDGAlgHom : A →ₗ[R] B) = ψ :=
    LinearMap.ext (DGAlgHom.toNonUnitalDGAlgHom_apply ψ)
  simp only [cobarHomEquivBarHom, Equiv.trans_apply]
  rw [← hψ, map_comp_barTwistingCochainEquiv_symm hC hΔ hA.toIsNonUnitalDGAlgebra]
  congr 2
  exact Subtype.ext
    ((cobarTwistingCochainEquiv_comp hC hA φ ψ).trans (congrArg (· ∘ₗ _) hψ.symm))

end Unital

end TauCeti.IsNonCounitalDGCoalgebra
