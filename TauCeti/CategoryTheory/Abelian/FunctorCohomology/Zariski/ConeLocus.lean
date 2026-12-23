/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.ProjectiveSpace
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Transfer
public import TauCeti.RingTheory.NoetherNormalization.GaloisClosure
public import TauCeti.RingTheory.TestRing
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed.LiftNearPrime

/-!
# Pull-back to the cone locus of a Noether normalization is injective

Let `k` be a field, `g : ι → L` a tuple in a `k`-algebra `L` and `Λ : κ → ι → k` linear forms.
The *cone locus* `TauCeti.CommAlgCat.projSpace.coneLocus Λ g` is the subfunctor of projective
space `projSpace k ι` of the points `[v]` such that `v` lies on the cone of `g`, some entry of `v`
is a unit and the values `Λ v` of the forms generate the unit ideal. The forms give a map
`coneProjection Λ g` from the cone locus to `projSpace k κ`, `[v] ↦ [Λ v]`.

Given a Galois closure of `Λ` (`TauCeti.IsNoetherNormalization.GaloisClosure`), we prove
`TauCeti.CommAlgCat.projSpace.precomp_free_injective_of_galoisClosure`: for a functor
`T : C ⥤ CommAlgCat k` whose values are test rings, a coefficient functor `F` with Zariski descent
and any functor `O` through which the cone locus maps to `projSpace k κ`, pull-back along
`ℤ[O] ⟶ ℤ[projSpace k κ]` is injective on `Extⁿ(-, F)` as soon as multiplication by non-zero
integers is. This is the transfer of `CategoryTheory.precomp_free_injective_of_isZariskiLocallyTop`
for the `|G|` maps from the Galois cover to `O`.

## References

* [ShortProof]: `src/Lib/Cohomology/PointClass/ProjectiveSpace.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
  `New.Variety.CutsOutLocus.IsNoetherNormalization.pullback_injective`, restated for the cone of
  `g` in place of a projective scheme.
* A. Suslin and V. Voevodsky, *Singular homology of abstract algebraic varieties*, Invent. Math.
  123 (1996), 61–94, §§4–6.
-/

public section

open CategoryTheory Abelian MvPolynomial

universe t w v u

namespace TauCeti.CommAlgCat.projSpace

variable {k : Type w} [Field k] {ι κ : Type w} [Fintype ι] {L : Type w} [CommRing L]
  [Algebra k L]

section Forms

variable {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- The values `∑ i, Λ j i • v i` of the linear forms `Λ` at a tuple `v`. -/
@[expose] def evalForms (Λ : κ → ι → k) (v : ι → A) : κ → A := fun j ↦ ∑ i, Λ j i • v i

/-- Unfolding `evalForms`. -/
theorem evalForms_apply (Λ : κ → ι → k) (v : ι → A) (j : κ) :
    evalForms Λ v j = ∑ i, Λ j i • v i :=
  rfl

/-- The forms are linear: rescaling the tuple rescales their values. -/
theorem evalForms_smul (Λ : κ → ι → k) (u : A) (v : ι → A) :
    evalForms Λ (u • v) = u • evalForms Λ v := by
  ext j
  simp [evalForms_apply, Finset.mul_sum]

/-- The values of the forms commute with maps of `k`-algebras. -/
theorem evalForms_comp (Λ : κ → ι → k) (f : A →ₐ[k] B) (v : ι → A) :
    evalForms Λ (f ∘ v) = f ∘ evalForms Λ v := by
  ext j
  simp [evalForms_apply]

end Forms

/-- A tuple whose values under the linear forms `Λ` generate the unit ideal is unimodular. -/
theorem span_range_eq_top_of_evalForms {A : Type*} [CommRing A] [Algebra k A] {Λ : κ → ι → k}
    {v : ι → A} (h : Ideal.span (Set.range (evalForms Λ v)) = ⊤) :
    Ideal.span (Set.range v) = ⊤ := by
  refine top_le_iff.mp (h ▸ Ideal.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  refine Ideal.sum_mem _ fun i _ ↦ ?_
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- The *cone locus* of the linear forms `Λ` and the tuple `g`: the points `[v]` of
`projSpace k ι` such that `v` lies on the cone of `g`, some entry of `v` is a unit and the values
`Λ v` of the forms generate the unit ideal. -/
@[expose] def coneLocus (Λ : κ → ι → k) (g : ι → L) : Subfunctor (projSpace.{w} k ι) where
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

/-- The point `[Λ v]` of `projSpace k κ` for a point `[v]` of the cone locus; see
`coneProjection`. -/
noncomputable def coneProjectionApp (Λ : κ → ι → k) (g : ι → L) (A : CommAlgCat.{w} k)
    (x : (coneLocus Λ g).toFunctor.obj A) : (projSpace.{w} k κ).obj A :=
  mk (evalForms Λ x.property.choose) x.property.choose_spec.choose_spec.2.2.2

/-- `coneProjectionApp` sends a point `x = [v]` of the cone locus to `[Λ v]`. -/
theorem coneProjectionApp_of_val_eq {Λ : κ → ι → k} {g : ι → L} {A : CommAlgCat.{w} k}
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

/-- The forms take the tuple `v ∘ Γ.b σ` to the images `v (Γ.f (X j))` of the variables. -/
theorem evalForms_comp_b (Γ : IsNoetherNormalization.GaloisClosure.{w, w} k Λ g)
    {A : Type*} [CommRing A] [Algebra k A] (v : Γ.B →ₐ[k] A) (σ : Γ.G) :
    evalForms Λ (v ∘ Γ.b σ) = fun j ↦ v (Γ.f (X j)) := by
  ext j
  rw [evalForms_comp, Function.comp_apply, evalForms_apply, Γ.eval_forms]

/-- The map from the Galois cover to the cone locus given by `σ`: `v ↦ [v ∘ Γ.b σ]`. -/
def galoisCoverToCone (Γ : IsNoetherNormalization.GaloisClosure.{w, w} k Λ g) (σ : Γ.G) :
    galoisCover Γ ⟶ (coneLocus Λ g).toFunctor where
  app A := TypeCat.ofHom fun v ↦
    ⟨mk (v.val ∘ Γ.b σ) (span_range_eq_top_of_evalForms (Λ := Λ)
      ((evalForms_comp_b Γ v.val σ).symm ▸ v.property.2)),
      (mk_mem_coneLocus_iff _).mpr ⟨(Γ.liesOnCone σ).map v.val, v.property.1 σ,
        (evalForms_comp_b Γ v.val σ).symm ▸ v.property.2⟩⟩
  naturality A B φ := by
    ext ⟨v, hv⟩
    exact Subtype.ext (map_mk φ _ _).symm

private theorem galoisCoverToCone_app_val (Γ : IsNoetherNormalization.GaloisClosure.{w, w} k Λ g)
    (σ : Γ.G) {A : CommAlgCat.{w} k} (v : (galoisCover Γ).obj A) :
    ((galoisCoverToCone Γ σ).app A v).val = mk (v.val ∘ Γ.b σ) (span_range_eq_top_of_evalForms
      (Λ := Λ) ((evalForms_comp_b Γ v.val σ).symm ▸ v.property.2)) :=
  rfl

/-- The projection of the point `[v ∘ Γ.b σ]` of the cone locus is `[v ∘ Γ.f ∘ X]`. -/
theorem galoisCoverToCone_app_coneProjection
    (Γ : IsNoetherNormalization.GaloisClosure.{w, w} k Λ g) (σ : Γ.G) {A : CommAlgCat.{w} k}
    (v : (galoisCover Γ).obj A) :
    (coneProjection Λ g).app A ((galoisCoverToCone Γ σ).app A v) =
      mk (fun j ↦ v.val (Γ.f (X j))) v.property.2 := by
  rw [coneProjection_app_of_val_eq _ (galoisCoverToCone_app_val Γ σ v)
    ((evalForms_comp_b Γ v.val σ).symm ▸ v.property.2)]
  exact mk_eq_mk_iff_exists_units.mpr ⟨1, by rw [one_smul, evalForms_comp_b]⟩

/-- The maps from the Galois cover to the cone locus all lie over `projSpace k κ`. -/
theorem galoisCoverToCone_comp_coneProjection
    (Γ : IsNoetherNormalization.GaloisClosure.{w, w} k Λ g) (σ : Γ.G) :
    galoisCoverToCone Γ σ ≫ coneProjection Λ g = galoisCoverToCone Γ 1 ≫ coneProjection Λ g := by
  ext A v
  exact (galoisCoverToCone_app_coneProjection Γ σ v).trans
    (galoisCoverToCone_app_coneProjection Γ 1 v).symm

private theorem galoisCover_map_val_apply
    (Γ : IsNoetherNormalization.GaloisClosure.{w, w} k Λ g) {A B : CommAlgCat.{w} k} (φ : A ⟶ B)
    (v : (galoisCover Γ).obj A) (r : Γ.B) :
    ((galoisCover Γ).map φ v).val r = φ.hom (v.val r) :=
  rfl

/-- Near a prime `m` of a test ring `A`, every point of `projSpace k κ` over `A` comes from the
Galois cover: after any map `φ : A ⟶ B` inverting some `a ∉ m`, it is the projection of a point of
the cone locus `[v ∘ Γ.b 1]` for a point `v` of the Galois cover over `B`. -/
theorem exists_galoisCover_near_prime [Finite κ]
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
      RingHom.ker ((aeval w : MvPolynomial κ k →ₐ[k] A) : MvPolynomial κ k →+* A) := by
    intro r hr
    rw [RingHom.mem_ker] at hr
    have hr0 : r = 0 := Γ.injective (a₁ := r) (a₂ := 0) (by simpa using hr)
    rw [hr0, RingHom.mem_ker, map_zero]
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
  refine ⟨y, (galoisCoverToCone_app_coneProjection Γ 1 y).trans ?_⟩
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
  rw [galoisCoverToCone_app_coneProjection, galoisCoverToCone_app_coneProjection] at h
  obtain ⟨u, hu⟩ := mk_eq_mk_iff_exists_units.mp h
  -- a geometric point of `A` at `m`: the algebraic closure of the fraction field of `A_m`
  let R := Localization.AtPrime m
  let K := AlgebraicClosure (FractionRing R)
  let ρ : A →+* K := (algebraMap (FractionRing R) K).comp
    ((algebraMap R (FractionRing R)).comp (algebraMap A R))
  let : Algebra k K := (ρ.comp (algebraMap k A)).toAlgebra
  let κ' : A →ₐ[k] K := { ρ with commutes' := fun _ ↦ rfl }
  have hinj (r r' : A) (hr : κ' r = κ' r') : algebraMap A R r = algebraMap A R r' :=
    IsFractionRing.injective R (FractionRing R) ((algebraMap (FractionRing R) K).injective hr)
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

section Pullback

variable {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} k)

/-- **Pull-back to the cone locus is injective.** Let `Γ` be a Galois closure of the linear forms
`Λ` at `g`, and `T : C ⥤ CommAlgCat k` a functor whose values are test rings. Let `O` be a functor
with maps `s` from the cone locus and `π` to `projSpace k κ` (both after `T`) whose composite is
the projection `[v] ↦ [Λ v]`. For a coefficient functor `F` with Zariski descent, if
multiplication by every non-zero integer is injective on `Extⁿ(ℤ[projSpace k κ], F)`, then
pull-back along `ℤ[π]` is injective on `Extⁿ(-, F)`. The `|G|` maps from the Galois cover to `O`
form a transfer for `π` (`CategoryTheory.precomp_free_injective_of_isZariskiLocallyTop`). -/
theorem precomp_free_injective_of_galoisClosure [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
    [Finite κ] (Γ : IsNoetherNormalization.GaloisClosure.{w, w} k Λ g)
    (hT : ∀ c, IsTestRing (T.obj c)) {F : C ⥤ AddCommGrpCat.{max u v w}}
    (hF : HasZariskiDescent.{t} (T ⋙ forget₂ (CommAlgCat.{w} k) CommRingCat.{w}) F)
    {O : C ⥤ Type (max u v w)}
    (s : T ⋙ (coneLocus Λ g).toFunctor ⋙ uliftFunctor.{max u v} ⟶ O)
    (π : O ⟶ T ⋙ projSpace.{w} k κ ⋙ uliftFunctor.{max u v})
    (hπ : s ≫ π = T.whiskerLeft (Functor.whiskerRight (coneProjection Λ g) uliftFunctor.{max u v}))
    (n : ℕ) (hcard : ∀ m : ℕ, m ≠ 0 → Function.Injective fun x : Ext.{t}
      ((T ⋙ projSpace.{w} k κ ⋙ uliftFunctor.{max u v}) ⋙ AddCommGrpCat.free) F n ↦ m • x) :
    Function.Injective
      ((Ext.mk₀ (Functor.whiskerRight π AddCommGrpCat.free)).precomp F (zero_add n)) := by
  classical
  let := Fintype.ofFinite Γ.G
  let t (σ : Γ.G) : T ⋙ galoisCover Γ ⋙ uliftFunctor.{max u v} ⟶ O :=
    T.whiskerLeft (Functor.whiskerRight (galoisCoverToCone Γ σ) uliftFunctor.{max u v}) ≫ s
  have ht (σ : Γ.G) : t σ ≫ π = t 1 ≫ π := by
    simp only [t, Category.assoc, hπ, ← Functor.whiskerLeft_comp, ← Functor.whiskerRight_comp,
      galoisCoverToCone_comp_coneProjection]
  have hp : t 1 ≫ π = T.whiskerLeft
      (Functor.whiskerRight (galoisCoverToCone Γ 1 ≫ coneProjection Λ g) uliftFunctor) := by
    simp only [t, Category.assoc, hπ, ← Functor.whiskerLeft_comp, ← Functor.whiskerRight_comp]
  refine precomp_free_injective_of_isZariskiLocallyTop _ hF t (t 1 ≫ π) ht ?_ ?_ n
    (hcard _ Fintype.card_ne_zero)
  · rw [hp]
    refine (Subfunctor.isZariskiLocallyTop_iff _ _).mpr fun c y m hm ↦ ?_
    have := hT c
    obtain ⟨a, ha, h⟩ := exists_galoisCover_near_prime Γ (T.obj c) m y.down
    refine ⟨a, ha, fun c' φ hφ ↦ ?_⟩
    obtain ⟨y', hy'⟩ := h (T.obj c') (T.map φ) hφ
    exact ⟨ULift.up y', congrArg ULift.up hy'⟩
  · rw [hp]
    refine (Subfunctor.isZariskiLocallyTop_iff _ _).mpr fun c x m hm ↦ ?_
    have := hT c
    obtain ⟨a, ha, τ, h⟩ := exists_shift_near_prime Γ (T.obj c) m x.val.1.down x.val.2.down
      (congrArg ULift.down x.property)
    refine ⟨a, ha, fun c' φ hφ ↦
      (mem_permutedPairs_iff _ _ _).mpr ⟨Equiv.mulLeft τ, fun σ ↦ ?_⟩⟩
    exact congrArg (fun z ↦ s.app c' (ULift.up z)) (h (T.obj c') (T.map φ) hφ σ)

/-- **Pull-back to the cone locus of a Noether normalization is injective.** Over a field `k` of
characteristic zero, let `Λ` be a Noether normalization of a tuple `g` in a field `L`. For any
functor `O` with maps `s` from the cone locus and `π` to `projSpace k κ` (after `T`) whose
composite is the projection, pull-back along `ℤ[π]` is injective on `Extⁿ(-, F)` (COH 7.2 (b)). -/
theorem precomp_free_injective_of_isNoetherNormalization
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})] [CharZero k] {L : Type w} [Field L]
    [Algebra k L] [Finite κ] {Λ : κ → ι → k} {g : ι → L} (hΛ : IsNoetherNormalization.{w} k Λ g)
    (hT : ∀ c, IsTestRing (T.obj c)) {F : C ⥤ AddCommGrpCat.{max u v w}}
    (hF : HasZariskiDescent.{t} (T ⋙ forget₂ (CommAlgCat.{w} k) CommRingCat.{w}) F)
    {O : C ⥤ Type (max u v w)}
    (s : T ⋙ (coneLocus Λ g).toFunctor ⋙ uliftFunctor.{max u v} ⟶ O)
    (π : O ⟶ T ⋙ projSpace.{w} k κ ⋙ uliftFunctor.{max u v})
    (hπ : s ≫ π = T.whiskerLeft (Functor.whiskerRight (coneProjection Λ g) uliftFunctor.{max u v}))
    (n : ℕ) (hcard : ∀ m : ℕ, m ≠ 0 → Function.Injective fun x : Ext.{t}
      ((T ⋙ projSpace.{w} k κ ⋙ uliftFunctor.{max u v}) ⋙ AddCommGrpCat.free) F n ↦ m • x) :
    Function.Injective
      ((Ext.mk₀ (Functor.whiskerRight π AddCommGrpCat.free)).precomp F (zero_add n)) :=
  precomp_free_injective_of_galoisClosure T (hΛ.nonempty_galoisClosure.{w, w}).some hT hF s π hπ
    n hcard

end Pullback

end TauCeti.CommAlgCat.projSpace
