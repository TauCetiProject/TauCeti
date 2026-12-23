/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.ProjectiveSpace
public import TauCeti.RingTheory.NoetherNormalization.GaloisClosure
public import TauCeti.RingTheory.TestRing
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed.LiftNearPrime

/-!
# The cone locus of linear forms in projective space and its Galois cover

Let `k` be a commutative ring, `g : ι → L` a tuple in a `k`-algebra `L` and `Λ : κ → ι → k`
linear forms. The *cone locus* `TauCeti.CommAlgCat.projSpace.coneLocus Λ g` is the subfunctor of
projective space `projSpace k ι` of the points `[v]` such that `v` lies on the cone of `g`, some
entry of `v` is a unit and the values `TauCeti.evalForms Λ v` of the forms generate the unit
ideal. The forms give a map `coneProjection Λ g` from the cone locus to `projSpace k κ`,
`[v] ↦ [Λ v]`.

A Galois closure `Γ` of `Λ` at `g` (`TauCeti.IsNoetherNormalization.GaloisClosure`) gives the
*Galois cover* `galoisCover Γ`, with one map `galoisCoverToCone Γ σ` to the cone locus for each
element `σ` of its group, all lying over `projSpace k κ`. Near each prime of a test ring:

* every point of `projSpace k κ` comes from the Galois cover (`exists_galoisCover_near_prime`);
* two points of the Galois cover with the same projection differ by a left shift in the group
  (`exists_shift_near_prime`).

These are the two density conditions of the transfer for the maps from the Galois cover, used in
`TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.ConeLocus`.

## References

* [ShortProof]: `src/Lib/Cohomology/PointClass/ProjectiveSpace.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), the lemmas
  before `New.Variety.CutsOutLocus.IsNoetherNormalization.pullback_injective`, restated for the
  cone of `g` in place of a projective scheme.
-/

public section

open CategoryTheory MvPolynomial

universe w

namespace TauCeti.IsNoetherNormalization.GaloisClosure

variable {k : Type w} [CommRing k] {ι κ : Type w} [Fintype ι] {L : Type w} [CommRing L]
  [Algebra k L] {Λ : κ → ι → k} {g : ι → L}

/-- The forms take the tuple `v ∘ Γ.b σ` to the images `v (Γ.f (X j))` of the variables. -/
theorem evalForms_comp_b (Γ : IsNoetherNormalization.GaloisClosure.{w, w} k Λ g)
    {A : Type*} [CommRing A] [Algebra k A] (v : Γ.B →ₐ[k] A) (σ : Γ.G) :
    evalForms Λ (v ∘ Γ.b σ) = fun j ↦ v (Γ.f (X j)) := by
  ext j
  rw [evalForms_comp, Function.comp_apply, evalForms_apply, Γ.eval_forms]

end TauCeti.IsNoetherNormalization.GaloisClosure

namespace TauCeti.CommAlgCat.projSpace

variable {k : Type w} [CommRing k] {ι κ : Type w} [Fintype ι] {L : Type w} [CommRing L]
  [Algebra k L]

/-- The *cone locus* of the linear forms `Λ` and the tuple `g`: the points `[v]` of
`projSpace k ι` such that `v` lies on the cone of `g`, some entry of `v` is a unit and the values
`Λ v` of the forms generate the unit ideal. -/
def coneLocus (Λ : κ → ι → k) (g : ι → L) : Subfunctor (projSpace.{w} k ι) where
  obj A := {x | ∃ (v : ι → A) (hv : Ideal.span (Set.range v) = ⊤), mk v hv = x ∧
    LiesOnCone k g v ∧ (∃ i, IsUnit (v i)) ∧ Ideal.span (Set.range (evalForms Λ v)) = ⊤}
  map {A B} f := by
    rintro _ ⟨v, hv, rfl, hc, ⟨i, hi⟩, hs⟩
    refine ⟨f.hom ∘ v, Ideal.span_range_comp_eq_top f.hom hv, (map_mk f v hv).symm,
      hc.map f.hom, ⟨i, hi.map f.hom⟩, ?_⟩
    rw [evalForms_comp]
    exact Ideal.span_range_comp_eq_top f.hom hs

/-- A point `[v]` lies in the cone locus exactly when `v` lies on the cone of `g`, has a unit
entry, and the values `Λ v` generate the unit ideal. -/
@[simp]
theorem mk_mem_coneLocus_iff {Λ : κ → ι → k} {g : ι → L} {A : CommAlgCat.{w} k} {v : ι → A}
    (hv : Ideal.span (Set.range v) = ⊤) :
    mk v hv ∈ (coneLocus Λ g).obj A ↔
      LiesOnCone k g v ∧ (∃ i, IsUnit (v i)) ∧ Ideal.span (Set.range (evalForms Λ v)) = ⊤ := by
  constructor
  · rintro ⟨w, hw, h, hc, ⟨i, hi⟩, hs⟩
    obtain ⟨u, rfl⟩ := mk_eq_mk_iff_exists_units.mp h
    refine ⟨?_, ⟨i, ?_⟩, ?_⟩
    · rw [Units.smul_def]
      exact hc.smul_right _
    · simpa [Units.smul_def] using u.isUnit.mul hi
    · rw [Units.smul_def, evalForms_smul, Pi.smul_def, Set.range_smul, Ideal.span,
        Submodule.span_smul_eq_of_isUnit _ _ u.isUnit]
      exact hs
  · rintro ⟨hc, hu, hs⟩
    exact ⟨v, hv, rfl, hc, hu, hs⟩

/-- The point `[Λ v]` of `projSpace k κ` for a point `[v]` of the cone locus; the component of
`coneProjection`. -/
private noncomputable def coneProjectionApp (Λ : κ → ι → k) (g : ι → L) (A : CommAlgCat.{w} k)
    (x : (coneLocus Λ g).toFunctor.obj A) : (projSpace.{w} k κ).obj A :=
  mk (evalForms Λ x.property.choose) x.property.choose_spec.choose_spec.2.2.2

private theorem coneProjectionApp_of_val_eq {Λ : κ → ι → k} {g : ι → L} {A : CommAlgCat.{w} k}
    (x : (coneLocus Λ g).toFunctor.obj A) {v : ι → A} {hv : Ideal.span (Set.range v) = ⊤}
    (hx : x.val = mk v hv) (hs : Ideal.span (Set.range (evalForms Λ v)) = ⊤) :
    coneProjectionApp Λ g A x = mk (evalForms Λ v) hs := by
  obtain ⟨u, hu⟩ := mk_eq_mk_iff_exists_units.mp
    (x.property.choose_spec.choose_spec.1.trans hx)
  refine mk_eq_mk_iff_exists_units.mpr ⟨u, ?_⟩
  have h' := congrArg (evalForms Λ) hu
  rw [Units.smul_def, evalForms_smul] at h'
  rw [Units.smul_def]
  exact h'

/-- The projection `[v] ↦ [Λ v]` from the cone locus of `Λ` and `g` to `projSpace k κ`. -/
noncomputable def coneProjection (Λ : κ → ι → k) (g : ι → L) :
    (coneLocus Λ g).toFunctor ⟶ projSpace.{w} k κ where
  app A := TypeCat.ofHom (coneProjectionApp Λ g A)
  naturality A B f := by
    ext ⟨x, hx⟩
    obtain ⟨v, hv, rfl, -, -, hs⟩ := id hx
    have hs' : Ideal.span (Set.range (evalForms Λ (f.hom ∘ v))) = ⊤ := by
      rw [evalForms_comp]
      exact Ideal.span_range_comp_eq_top f.hom hs
    have h₁ : coneProjectionApp Λ g B ((coneLocus Λ g).toFunctor.map f ⟨_, hx⟩) =
        mk (evalForms Λ (f.hom ∘ v)) hs' :=
      coneProjectionApp_of_val_eq _ (map_mk f v hv) hs'
    have h₂ : coneProjectionApp Λ g A ⟨_, hx⟩ = mk (evalForms Λ v) hs :=
      coneProjectionApp_of_val_eq _ rfl hs
    refine h₁.trans (Eq.trans ?_ (congrArg ((projSpace.{w} k κ).map f) h₂).symm)
    rw [map_mk]
    exact mk_eq_mk_iff_exists_units.mpr ⟨1, by rw [one_smul, evalForms_comp]⟩

/-- The projection of the cone locus sends a point `x = [v]` to `[Λ v]`. -/
theorem coneProjection_app_of_val_eq {Λ : κ → ι → k} {g : ι → L} {A : CommAlgCat.{w} k}
    (x : (coneLocus Λ g).toFunctor.obj A) {v : ι → A} {hv : Ideal.span (Set.range v) = ⊤}
    (hx : x.val = mk v hv) (hs : Ideal.span (Set.range (evalForms Λ v)) = ⊤) :
    (coneProjection Λ g).app A x = mk (evalForms Λ v) hs :=
  coneProjectionApp_of_val_eq x hx hs

variable {Λ : κ → ι → k} {g : ι → L}

/-- The *Galois cover* of a Galois closure `Γ` of the linear forms `Λ` at `g`: the `k`-algebra
maps `v : Γ.B → A` such that each tuple `v ∘ Γ.b σ` has a unit entry and the values
`v (Γ.f (X j))` generate the unit ideal. -/
@[expose] def galoisCover (Γ : IsNoetherNormalization.GaloisClosure.{w, w} k Λ g) :
    CommAlgCat.{w} k ⥤ Type w where
  obj A := {v : Γ.B →ₐ[k] A // (∀ σ, ∃ i, IsUnit (v (Γ.b σ i))) ∧
    Ideal.span (Set.range fun j ↦ v (Γ.f (X j))) = ⊤}
  map φ := TypeCat.ofHom fun v ↦ ⟨φ.hom.comp v.val,
    fun σ ↦ (v.property.1 σ).imp fun _ hi ↦ hi.map φ.hom, by
      simpa only [AlgHom.comp_apply] using Ideal.span_range_comp_eq_top φ.hom v.property.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The Galois cover acts on maps by composition: `(galoisCover Γ).map φ v` is `φ ∘ v`. -/
@[simp]
theorem galoisCover_map_val_apply (Γ : IsNoetherNormalization.GaloisClosure.{w, w} k Λ g)
    {A B : CommAlgCat.{w} k} (φ : A ⟶ B) (v : (galoisCover Γ).obj A) (r : Γ.B) :
    ((galoisCover Γ).map φ v).val r = φ.hom (v.val r) :=
  rfl

/-- The map from the Galois cover to the cone locus given by `σ`: `v ↦ [v ∘ Γ.b σ]`. -/
def galoisCoverToCone (Γ : IsNoetherNormalization.GaloisClosure.{w, w} k Λ g) (σ : Γ.G) :
    galoisCover Γ ⟶ (coneLocus Λ g).toFunctor where
  app A := TypeCat.ofHom fun v ↦
    ⟨mk (v.val ∘ Γ.b σ) (span_range_eq_top_of_evalForms (Λ := Λ)
      ((Γ.evalForms_comp_b v.val σ).symm ▸ v.property.2)),
      (mk_mem_coneLocus_iff _).mpr ⟨(Γ.liesOnCone σ).map v.val, v.property.1 σ,
        (Γ.evalForms_comp_b v.val σ).symm ▸ v.property.2⟩⟩
  naturality A B φ := by
    ext ⟨v, hv⟩
    exact Subtype.ext (map_mk φ _ _).symm

/-- The map `galoisCoverToCone Γ σ` sends a point `v` of the Galois cover to `[v ∘ Γ.b σ]`.
Not `@[simp]`: `simp` first unfolds `Subfunctor.toFunctor_obj` in the left-hand side, so the
lemma would never fire (`simpNF`). -/
theorem galoisCoverToCone_app_val (Γ : IsNoetherNormalization.GaloisClosure.{w, w} k Λ g)
    (σ : Γ.G) {A : CommAlgCat.{w} k} (v : (galoisCover Γ).obj A) :
    ((galoisCoverToCone Γ σ).app A v).val = mk (v.val ∘ Γ.b σ) (span_range_eq_top_of_evalForms
      (Λ := Λ) ((Γ.evalForms_comp_b v.val σ).symm ▸ v.property.2)) :=
  (rfl)

/-- The projection of the point `[v ∘ Γ.b σ]` of the cone locus is `[v ∘ Γ.f ∘ X]`. Not
`@[simp]`: `simp` first unfolds `Subfunctor.toFunctor_obj` in the left-hand side, so the lemma
would never fire (`simpNF`). -/
theorem coneProjection_app_galoisCoverToCone_app
    (Γ : IsNoetherNormalization.GaloisClosure.{w, w} k Λ g) (σ : Γ.G) {A : CommAlgCat.{w} k}
    (v : (galoisCover Γ).obj A) :
    (coneProjection Λ g).app A ((galoisCoverToCone Γ σ).app A v) =
      mk (fun j ↦ v.val (Γ.f (X j))) v.property.2 := by
  rw [coneProjection_app_of_val_eq _ (galoisCoverToCone_app_val Γ σ v)
    ((Γ.evalForms_comp_b v.val σ).symm ▸ v.property.2)]
  exact mk_eq_mk_iff_exists_units.mpr ⟨1, by rw [one_smul, Γ.evalForms_comp_b]⟩

/-- The maps from the Galois cover to the cone locus all lie over `projSpace k κ`. -/
theorem galoisCoverToCone_comp_coneProjection
    (Γ : IsNoetherNormalization.GaloisClosure.{w, w} k Λ g) (σ : Γ.G) :
    galoisCoverToCone Γ σ ≫ coneProjection Λ g = galoisCoverToCone Γ 1 ≫ coneProjection Λ g := by
  ext A v
  exact (coneProjection_app_galoisCoverToCone_app Γ σ v).trans
    (coneProjection_app_galoisCoverToCone_app Γ 1 v).symm

/-- Near a prime `m` of a test ring `A`, every point of `projSpace k κ` over `A` comes from the
Galois cover: after any map `φ : A ⟶ B` inverting some `a ∉ m`, it is the projection of a point of
the cone locus `[v ∘ Γ.b 1]` for a point `v` of the Galois cover over `B`. -/
theorem exists_galoisCover_near_prime [IsNoetherianRing k] [Finite κ]
    (Γ : IsNoetherNormalization.GaloisClosure.{w, w} k Λ g) (A : CommAlgCat.{w} k)
    [IsTestRing A] (m : Ideal A) [m.IsPrime] (x : (projSpace.{w} k κ).obj A) :
    ∃ a ∉ m, ∀ (B : CommAlgCat.{w} k) (φ : A ⟶ B), IsUnit (φ.hom a) →
      ∃ y : (galoisCover Γ).obj B,
        (coneProjection Λ g).app B ((galoisCoverToCone Γ 1).app B y) =
          (projSpace.{w} k κ).map φ x := by
  induction x using projSpace.inductionOn with | _ w hw => ?_
  have hint : Γ.f.toRingHom.IsIntegral := RingHom.IsIntegral.of_finite Γ.finite
  have hfp : Γ.f.toRingHom.FinitePresentation :=
    RingHom.FinitePresentation.of_finiteType.mp Γ.finite.finiteType
  have hker : RingHom.ker (Γ.f : MvPolynomial κ k →+* Γ.B) ≤
      RingHom.ker ((aeval w : MvPolynomial κ k →ₐ[k] A) : MvPolynomial κ k →+* A) :=
    ((RingHom.injective_iff_ker_eq_bot _).mp Γ.injective).trans_le bot_le
  have hspan : Ideal.span (Set.range ((aeval w : MvPolynomial κ k →ₐ[k] A) ∘ X)) = ⊤ := by
    simpa [Function.comp_def] using hw
  obtain ⟨a, ha, i, v, hv, hunit⟩ :=
    IsAbsolutelyIntegrallyClosed.exists_algHom_lift_away_isUnit_coord m Γ.f (aeval w) hint hfp
      hker Λ X Γ.b Γ.eval_forms hspan
  refine ⟨a, ha, fun B φ hφ ↦ ?_⟩
  let ψ : Localization.Away a →ₐ[k] B := IsLocalization.Away.liftAlgHom a hφ
  have key (j : κ) : (ψ.comp v) (Γ.f (X j)) = φ.hom (w j) := by
    have h := congrArg (fun χ : MvPolynomial κ k →ₐ[k] Localization.Away a ↦ ψ (χ (X j))) hv
    simpa [ψ] using h
  have hspan' : Ideal.span (Set.range fun j ↦ (ψ.comp v) (Γ.f (X j))) = ⊤ := by
    simpa only [key] using Ideal.span_range_comp_eq_top φ.hom hw
  let y : (galoisCover Γ).obj B := ⟨ψ.comp v, fun σ ↦ ⟨i σ, (hunit σ).map ψ⟩, hspan'⟩
  refine ⟨y, (coneProjection_app_galoisCoverToCone_app Γ 1 y).trans ?_⟩
  rw [map_mk]
  exact mk_eq_mk_iff_exists_units.mpr ⟨1, by ext j; rw [one_smul]; exact key j⟩

/-- Near a prime `m` of a test ring `A`, two points `y₀`, `y₁` of the Galois cover with the same
projection differ by a left shift `τ` of the Galois group: after any map `φ : A ⟶ B` inverting
some `a ∉ m`, the points `[y₁ ∘ Γ.b σ]` and `[y₀ ∘ Γ.b (τ * σ)]` of the cone locus agree. -/
theorem exists_shift_near_prime (Γ : IsNoetherNormalization.GaloisClosure.{w, w} k Λ g)
    (A : CommAlgCat.{w} k) [IsTestRing A] (m : Ideal A) [m.IsPrime]
    (y₀ y₁ : (galoisCover Γ).obj A)
    (h : (coneProjection Λ g).app A ((galoisCoverToCone Γ 1).app A y₀) =
      (coneProjection Λ g).app A ((galoisCoverToCone Γ 1).app A y₁)) :
    ∃ a ∉ m, ∃ τ : Γ.G, ∀ (B : CommAlgCat.{w} k) (φ : A ⟶ B), IsUnit (φ.hom a) → ∀ σ : Γ.G,
      (galoisCoverToCone Γ σ).app B ((galoisCover Γ).map φ y₁) =
        (galoisCoverToCone Γ (τ * σ)).app B ((galoisCover Γ).map φ y₀) := by
  classical
  rw [coneProjection_app_galoisCoverToCone_app, coneProjection_app_galoisCoverToCone_app] at h
  obtain ⟨u, hu⟩ := mk_eq_mk_iff_exists_units.mp h
  -- a geometric point of `A` at `m`: the fraction field of the valuation ring `A_m` is
  -- algebraically closed (`IsAbsolutelyIntegrallyClosed.isAlgClosed_fractionRing`)
  let R := Localization.AtPrime m
  let K := FractionRing R
  let κ' : A →ₐ[k] K := (IsScalarTower.toAlgHom k R K).comp (IsScalarTower.toAlgHom k A R)
  have hinj (r r' : A) (hr : κ' r = κ' r') : algebraMap A R r = algebraMap A R r' :=
    IsFractionRing.injective R K (by simpa [κ'] using hr)
  obtain ⟨τ, hτ⟩ := Γ.exists_shift (κ'.comp y₀.val) (κ'.comp y₁.val) (κ' u) fun j ↦ by
    simpa [Units.smul_def] using congrArg κ' (congrFun hu j)
  have hloc (l : Γ.G × ι) : ∃ c : m.primeCompl,
      c * y₁.val (Γ.b l.1 l.2) = c * (u * y₀.val (Γ.b (τ * l.1) l.2)) :=
    (IsLocalization.eq_iff_exists m.primeCompl R).mp
      (hinj _ _ ((hτ l.1 l.2).trans (map_mul κ' _ _).symm))
  choose c hc using hloc
  let := Fintype.ofFinite Γ.G
  refine ⟨∏ l, (c l : A), m.primeCompl.prod_mem fun l _ ↦ (c l).property, τ,
    fun B φ hφ σ ↦ ?_⟩
  rw [map_prod, IsUnit.prod_univ_iff] at hφ
  refine Subtype.ext ((galoisCoverToCone_app_val Γ σ _).trans (Eq.trans ?_
    (galoisCoverToCone_app_val Γ (τ * σ) _).symm))
  refine (mk_eq_mk_iff_exists_units.mpr ⟨Units.map φ.hom.toMonoidHom u, ?_⟩).symm
  ext i
  rw [Pi.smul_apply, Units.smul_def, Function.comp_apply, Function.comp_apply,
    galoisCover_map_val_apply, galoisCover_map_val_apply, smul_eq_mul]
  refine (hφ (σ, i)).mul_left_cancel ?_
  simpa [map_mul, Units.coe_map] using (congrArg φ.hom (hc (σ, i))).symm

end TauCeti.CommAlgCat.projSpace
