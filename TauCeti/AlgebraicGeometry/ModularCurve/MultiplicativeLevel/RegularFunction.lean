/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.TateNormalForm
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.WeakArithmeticForm
public import TauCeti.AlgebraicGeometry.Scheme.SectionValue
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.Topology.Algebra.PointTopology.Scheme.Basic

/-!
# Weak arithmetic modular forms are regular functions on `Y₁(N)`

Let `K` be a commutative ring with a primitive section `ζ` of `μ_N`, for `N ≥ 4`. This file
identifies the weak arithmetic modular forms of weight `k` on `Γ₁(N)` over `K`
(`TauCeti.IsWeakArithmeticForm`) with the regular functions on the scheme
`Y₁(N)_K = Spec K × Y₁(N)`.

Every `μ_N`-marked curve `X` over a `K`-algebra `A` has a unique Tate normal form. It gives a change
of variables `C`, with scale `u`, and an `A`-point `x` of `Y₁(N)_K`. A regular function `t` on
`Y₁(N)_K` defines the rule

`X ↦ u ^ k * t(x)` (`TauCeti.regularFunctionRule`),

which is a weak arithmetic modular form of weight `k`. The main result
`TauCeti.IsWeakArithmeticForm.existsUnique_regularFunctionRule_eq` says that every weak arithmetic
modular form of weight `k` is the rule of exactly one `t`. The reason is that `Y₁(N)_K` is affine,
`Y₁(N)_K = Spec R`: a form has a value `t ∈ R` at the marked curve of the tautological `R`-point,
and since every marked curve is, up to a change of variables, a base change of that one, `t`
determines the form.

The correspondence depends on the trivialization of the invariant differentials by the Tate normal
form: the rule of `t = 1` in weight `k` takes the value `1` at every Tate normal form.

## Main definitions

* `TauCeti.MuMarkedWeierstrassCurve.toProdYOnePoint`: the point of `Y₁(N)_K` given by a marked curve
  over a `K`-algebra.
* `TauCeti.regularFunctionRule`: the rule of weight `k` of a regular function.
* `TauCeti.regularFunctionEquivWeakArithmeticForms`: the `K`-linear isomorphism from the
  regular functions on `Y₁(N)_K` to the weak arithmetic modular forms of weight `k`.

## Main results

* `TauCeti.isWeakArithmeticForm_regularFunctionRule`: the rule of a regular function is a weak
  arithmetic modular form.
* `TauCeti.IsWeakArithmeticForm.existsUnique_regularFunctionRule_eq`: every weak arithmetic modular
  form is the rule of exactly one regular function.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.
* D. Loeffler, *Modular curves*, lecture notes, §3.3.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry WeierstrassCurve
open TauCeti.AlgebraicGeometry.UniversalTate TauCeti.GroupScheme TauCeti.WeierstrassCurve
open TauCeti.MuMarkedWeierstrassCurve

universe u

namespace TauCeti

variable {K : Type u} [CommRing K] {N : ℕ} [NeZero N]
  {ζ : 𝟙_ (Over (Spec (.of K))) ⟶ (mu (Spec (.of K)) N).X} (hζ : IsPrimitiveSection ζ)
  (hN : 4 ≤ N) {k l : ℤ}

namespace MuMarkedWeierstrassCurve

section

variable {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

/-- **The point of `Y₁(N)_K` given by a marked curve** over a `K`-algebra `A`, for `N ≥ 4`: the
`A`-point of `Spec K × Y₁(N)` over `Spec K` whose coordinates are the coefficients of the Tate
normal form. -/
noncomputable def toProdYOnePoint (X : MuMarkedWeierstrassCurve A N) :
    Spec (.of A) ⟶ Spec (.of K) ⨯ yOne.{u} N :=
  prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (X.toYOnePoint (hζ.pullback (Spec.map (CommRingCat.ofHom (algebraMap K A)))) hN)

/-- The point of `Y₁(N)_K` given by a marked curve over `A` lies over `Spec A ⟶ Spec K`. -/
@[reassoc (attr := simp)]
theorem toProdYOnePoint_fst (X : MuMarkedWeierstrassCurve A N) :
    X.toProdYOnePoint hζ hN ≫ prod.fst = Spec.map (CommRingCat.ofHom (algebraMap K A)) :=
  prod.lift_fst _ _

/-- The point of `Y₁(N)_K` given by a marked curve lies over the point of `Y₁(N)` given by it. -/
@[reassoc (attr := simp)]
theorem toProdYOnePoint_snd (X : MuMarkedWeierstrassCurve A N) :
    X.toProdYOnePoint hζ hN ≫ prod.snd = X.toYOnePoint
      (hζ.pullback (Spec.map (CommRingCat.ofHom (algebraMap K A)))) hN :=
  prod.lift_snd _ _

/-- The point of `Y₁(N)_K` given by a marked curve does not change under changes of variables. -/
@[simp]
theorem toProdYOnePoint_variableChange (C : VariableChange A) (X : MuMarkedWeierstrassCurve A N) :
    (C • X).toProdYOnePoint hζ hN = X.toProdYOnePoint hζ hN := by
  ext1 <;> simp

/-- The change of variables to Tate normal form, for the pullbacks of a section `ζ` over `K`,
commutes with homomorphisms of `K`-algebras. -/
@[simp]
theorem toTateNormalForm_map_algHom (φ : A →ₐ[K] B) (X : MuMarkedWeierstrassCurve A N) :
    (X.map (φ : A →+* B)).toTateNormalForm (hζ.pullback (Spec.map (CommRingCat.ofHom
      (algebraMap K B)))) hN = (X.toTateNormalForm (hζ.pullback (Spec.map (CommRingCat.ofHom
        (algebraMap K A)))) hN).map (φ : A →+* B) :=
  (toTateNormalForm_congr _ hN (muSectionPullback_algebraMap ζ φ).symm _).trans
    (toTateNormalForm_map (hζ.pullback _) hN _ X)

/-- The point of `Y₁(N)_K` given by a marked curve commutes with homomorphisms of `K`-algebras. -/
@[simp]
theorem toProdYOnePoint_map (φ : A →ₐ[K] B) (X : MuMarkedWeierstrassCurve A N) :
    (X.map (φ : A →+* B)).toProdYOnePoint hζ hN =
      Spec.map (CommRingCat.ofHom (φ : A →+* B)) ≫ X.toProdYOnePoint hζ hN := by
  ext1
  · rw [Category.assoc, toProdYOnePoint_fst, toProdYOnePoint_fst, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, φ.comp_algebraMap]
  · rw [Category.assoc, toProdYOnePoint_snd, toProdYOnePoint_snd]
    exact (toYOnePoint_congr _ hN (muSectionPullback_algebraMap ζ φ).symm _).trans
      (toYOnePoint_map (hζ.pullback _) hN _ X)

/-- The marked curve of an `A`-point `f` of `Y₁(N)` gives the point of `Y₁(N)_K` over `f`. -/
@[simp]
theorem toProdYOnePoint_ofYOnePoint (f : Spec (.of A) ⟶ yOne.{u} N) :
    (ofYOnePoint (hζ.pullback (Spec.map (CommRingCat.ofHom (algebraMap K A)))) f).toProdYOnePoint
      hζ hN = prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K A))) f := by
  ext1 <;> simp

end

end MuMarkedWeierstrassCurve

/-! ### The rule of a regular function -/

/-- **The rule of weight `k` of a regular function** `t` on `Y₁(N)_K`, for `N ≥ 4`: its value at a
marked curve `X` over a `K`-algebra is `u ^ k * t(x)`, for `u` the scale of the change of variables
from `X` to its Tate normal form and `x` the point of `Y₁(N)_K` given by `X`. -/
noncomputable def regularFunctionRule (k : ℤ) (t : Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤))
    (A : CommAlgCat.{u} K) (X : MuMarkedWeierstrassCurve A N) : A :=
  ↑((X.toTateNormalForm (hζ.pullback (Spec.map (CommRingCat.ofHom (algebraMap K A)))) hN).u ^ k) *
    (X.toProdYOnePoint hζ hN).sectionValue t

/-- The defining formula of the rule of a regular function. -/
theorem regularFunctionRule_apply (t : Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤))
    (A : CommAlgCat.{u} K) (X : MuMarkedWeierstrassCurve A N) :
    regularFunctionRule hζ hN k t A X = ↑((X.toTateNormalForm (hζ.pullback (Spec.map
      (CommRingCat.ofHom (algebraMap K A)))) hN).u ^ k) *
        (X.toProdYOnePoint hζ hN).sectionValue t :=
  (rfl)

/-- At the marked curve of an `A`-point of `Y₁(N)`, the rule of `t` takes the value of `t` at that
point, in every weight. -/
@[simp]
theorem regularFunctionRule_ofYOnePoint (t : Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤))
    (A : CommAlgCat.{u} K) (f : Spec (.of A) ⟶ yOne.{u} N) :
    regularFunctionRule hζ hN k t A (ofYOnePoint (hζ.pullback (Spec.map
      (CommRingCat.ofHom (algebraMap K A)))) f) =
        (prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K A))) f).sectionValue t := by
  simp [regularFunctionRule_apply, VariableChange.one_def]

/-- Over `K` itself, the rule of `t` takes at the marked curve of a point of `Y₁(N)` the value of
`t` at that point. -/
@[simp]
theorem regularFunctionRule_ofYOnePoint_self (t : Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤))
    (f : Spec (.of K) ⟶ yOne.{u} N) :
    regularFunctionRule hζ hN k t (.of K K) (ofYOnePoint hζ f) =
      (prod.lift (𝟙 _) f).sectionValue t := by
  have h := _root_.AlgebraicGeometry.Spec.map_algebraMap_self K
  rw [← h, ← regularFunctionRule_ofYOnePoint hζ hN t (.of K K)]
  exact congrArg _ (ofYOnePoint_congr _ (by rw [h, muSectionPullback_id]) _)

/-- The rule of a sum of regular functions is the sum of the rules. -/
@[simp]
theorem regularFunctionRule_add (s t : Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤)) :
    regularFunctionRule hζ hN k (s + t) =
      regularFunctionRule hζ hN k s + regularFunctionRule hζ hN k t := by
  ext A X
  simp only [regularFunctionRule_apply, Pi.add_apply, Scheme.Hom.sectionValue_add, mul_add]

/-- The rule of the function `0` is `0`. -/
@[simp]
theorem regularFunctionRule_zero :
    regularFunctionRule hζ hN k (0 : Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤)) = 0 := by
  ext A X
  simp [regularFunctionRule_apply]

/-- The rule of the negative of a regular function is the negative of the rule. -/
@[simp]
theorem regularFunctionRule_neg (t : Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤)) :
    regularFunctionRule hζ hN k (-t) = -regularFunctionRule hζ hN k t := by
  ext A X
  simp [regularFunctionRule_apply]

/-- The rule of a difference of regular functions is the difference of the rules. -/
@[simp]
theorem regularFunctionRule_sub (s t : Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤)) :
    regularFunctionRule hζ hN k (s - t) =
      regularFunctionRule hζ hN k s - regularFunctionRule hζ hN k t := by
  ext A X
  simp [regularFunctionRule_apply, mul_sub]

/-- The rule of a product of regular functions is the product of the rules, the weights adding. -/
theorem regularFunctionRule_mul (s t : Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤)) :
    regularFunctionRule hζ hN (k + l) (s * t) =
      regularFunctionRule hζ hN k s * regularFunctionRule hζ hN l t := by
  ext A X
  simp only [regularFunctionRule_apply, Pi.mul_apply, Scheme.Hom.sectionValue_mul, zpow_add,
    Units.val_mul]
  ring

/-- In weight zero, the rule of the function `1` is the constant rule `1`. -/
@[simp]
theorem regularFunctionRule_one :
    regularFunctionRule hζ hN 0 (1 : Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤)) = 1 := by
  ext A X
  simp [regularFunctionRule_apply, Scheme.Hom.sectionValue_one _ (Scheme.Hom.preimage_top _)]

/-- The rule is `K`-linear in the regular function, for the `K`-algebra structure on the regular
functions given by the projection `Y₁(N)_K ⟶ Spec K`. -/
@[simp]
theorem regularFunctionRule_smul (c : K) (t : Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤)) :
    letI := (prod.fst : Spec (.of K) ⨯ yOne.{u} N ⟶ _).sectionsAlgebra ⊤
    regularFunctionRule hζ hN k (c • t) = c • regularFunctionRule hζ hN k t := by
  let := (prod.fst : Spec (.of K) ⨯ yOne.{u} N ⟶ _).sectionsAlgebra ⊤
  ext A X
  have hc : (X.toProdYOnePoint hζ hN).sectionValue
      (algebraMap K Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤) c) = algebraMap K A c := by
    rw [Scheme.Hom.algebraMap_sections, CommRingCat.comp_apply]
    exact (SchemePointTopology.Points.sectionValue_appLE ⟨_, X.toProdYOnePoint_fst hζ hN⟩ _
      (Scheme.Hom.preimage_top _) _).trans (by rw [Iso.inv_hom_id_apply])
  simp only [regularFunctionRule_apply, Pi.smul_apply, Algebra.smul_def,
    Scheme.Hom.sectionValue_mul, hc]
  ring

/-- **The rule of a regular function is a weak arithmetic modular form** of weight `k`, for every
integer `k`. -/
theorem isWeakArithmeticForm_regularFunctionRule (k : ℤ) (t : Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤)) :
    IsWeakArithmeticForm k (regularFunctionRule hζ hN k t) where
  hasWeight A := hasWeight_iff.mpr fun C X ↦ by
    simp only [regularFunctionRule_apply, toTateNormalForm_variableChange,
      toProdYOnePoint_variableChange, VariableChange.mul_def, VariableChange.inv_def, mul_zpow,
      inv_zpow', Units.val_mul]
    ring
  apply_map {A B} φ X := by
    rw [regularFunctionRule_apply, toTateNormalForm_map_algHom hζ, toProdYOnePoint_map,
      Scheme.Hom.sectionValue_specMap_comp _ _ (Scheme.Hom.preimage_top _),
      regularFunctionRule_apply, map_mul]
    congr 1
    simp only [VariableChange.map, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass,
      RingHom.coe_coe]

/-! ### Every form is the rule of a regular function -/

variable (K N) in
omit [NeZero N] in
-- `Y₁(N)_K` is affine, so it is the spectrum of the `K`-algebra of its regular functions.
private theorem exists_isIso_specMap_eq : ∃ (R : CommAlgCat.{u} K)
    (e : Spec (.of R) ⟶ Spec (.of K) ⨯ yOne.{u} N),
      IsIso e ∧ e ≫ prod.fst = Spec.map (CommRingCat.ofHom (algebraMap K R)) ∧
        Function.Bijective (e.sectionValue (U := ⊤)) := by
  let π : Spec (.of K) ⨯ yOne.{u} N ⟶ Spec (.of K) := prod.fst
  let := π.sectionsAlgebra ⊤
  have hY := isAffineOpen_top (Spec (.of K) ⨯ yOne.{u} N)
  have : IsIso hY.fromSpec := by
    rw [IsAffineOpen.fromSpec_top]
    infer_instance
  -- the ring underlying `CommAlgCat.of K Γ(Y₁(N)_K, ⊤)` is `Γ(Y₁(N)_K, ⊤)` by definition
  exact ⟨.of K Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤), hY.fromSpec, this, π.fromSpec_toSpec hY,
    funext (Scheme.Hom.sectionValue_fromSpec hY) ▸ Function.bijective_id⟩

-- For an isomorphism `e : Spec R ≅ Y₁(N)_K` over `K`, every marked curve over a `K`-algebra `A` has
-- as Tate normal form a base change of the marked curve of the `R`-point `e` of `Y₁(N)_K`.
private theorem exists_map_ofYOnePoint_eq {R : CommAlgCat.{u} K}
    {e : Spec (.of R) ⟶ Spec (.of K) ⨯ yOne.{u} N} [IsIso e]
    (he : e ≫ prod.fst = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (A : CommAlgCat.{u} K) (X : MuMarkedWeierstrassCurve A N) :
    ∃ φ : R →ₐ[K] A,
      Spec.map (CommRingCat.ofHom (φ : R →+* A)) ≫ e = X.toProdYOnePoint hζ hN ∧
      (ofYOnePoint (hζ.pullback (Spec.map (CommRingCat.ofHom (algebraMap K R))))
        (e ≫ prod.snd)).map (φ : R →+* A) =
          X.toTateNormalForm (hζ.pullback (Spec.map (CommRingCat.ofHom (algebraMap K A)))) hN •
            X := by
  obtain ⟨φ, hφ⟩ := AlgebraicGeometry.exists_algHom_SpecMap_eq (R := K)
    (X.toProdYOnePoint hζ hN ≫ inv e) (by
      rw [Spec.algebraMap, ← he, Category.assoc, IsIso.inv_hom_id_assoc, toProdYOnePoint_fst])
  have hφe : Spec.map (CommRingCat.ofHom (φ : R →+* A)) ≫ e = X.toProdYOnePoint hζ hN := by
    rw [← AlgHom.toRingHom_eq_coe, hφ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨φ, hφe, ?_⟩
  rw [MuMarkedWeierstrassCurve.toTateNormalForm_smul, map_ofYOnePoint, reassoc_of% hφe,
    toProdYOnePoint_snd]
  exact ofYOnePoint_congr _ (muSectionPullback_algebraMap ζ φ) _

/-- **Weak arithmetic modular forms are regular functions on `Y₁(N)`.** Let `K` be a commutative
ring with a primitive section of `μ_N`, for `N ≥ 4`. Every weak arithmetic modular form of weight
`k` on `Γ₁(N)` over `K` is the rule of weight `k` of exactly one regular function on `Y₁(N)_K`. -/
theorem IsWeakArithmeticForm.existsUnique_regularFunctionRule_eq
    {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A}
    (hf : IsWeakArithmeticForm k f) : ∃! t, regularFunctionRule hζ hN k t = f := by
  obtain ⟨R, e, _, he, hbij⟩ := exists_isIso_specMap_eq K N
  -- the universal marked curve
  let U : MuMarkedWeierstrassCurve R N := ofYOnePoint (hζ.pullback (Spec.map
    (CommRingCat.ofHom (algebraMap K R)))) (e ≫ prod.snd)
  have hU (t) : regularFunctionRule hζ hN k t R U = e.sectionValue t := by
    rw [regularFunctionRule_ofYOnePoint, ← he, ← prod.comp_lift, prod.lift_fst_snd,
      Category.comp_id]
  obtain ⟨t, ht⟩ := hbij.surjective (f R U)
  refine ⟨t, ?_, fun t' ht' ↦ hbij.injective (by rw [ht, ← hU, ht'])⟩
  ext A X
  obtain ⟨φ, hφ, hX⟩ := exists_map_ofYOnePoint_eq hζ hN he A X
  rw [regularFunctionRule_apply, ← hφ, Scheme.Hom.sectionValue_specMap_comp _ _
    (Scheme.Hom.preimage_top _), ht, (hf.hasWeight A).apply_of_smul_eq hX.symm, hf.apply_map,
    CommRingCat.ofHom_apply, RingHom.coe_coe]

/-- A regular function is determined by its rule of weight `k`. -/
theorem regularFunctionRule_injective (k : ℤ) :
    Function.Injective (regularFunctionRule (N := N) hζ hN k) := fun _ t h ↦
  have ht := isWeakArithmeticForm_regularFunctionRule hζ hN k t
  (ht.existsUnique_regularFunctionRule_eq hζ hN).unique h rfl

/-- Regular functions with the same rule of weight `k` are equal. -/
@[simp]
theorem regularFunctionRule_inj {s t : Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤)} :
    regularFunctionRule hζ hN k s = regularFunctionRule hζ hN k t ↔ s = t :=
  (regularFunctionRule_injective hζ hN k).eq_iff

/-- **The weak arithmetic modular forms of weight `k` as regular functions on `Y₁(N)_K`**: the
`K`-linear isomorphism which sends a regular function to its rule of weight `k`, for `N ≥ 4`. The
regular functions are a `K`-algebra through the projection `Y₁(N)_K ⟶ Spec K`. -/
noncomputable def regularFunctionEquivWeakArithmeticForms (k : ℤ) :
    letI := (prod.fst : Spec (.of K) ⨯ yOne.{u} N ⟶ _).sectionsAlgebra ⊤
    Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤) ≃ₗ[K] weakArithmeticForms K N k :=
  letI := (prod.fst : Spec (.of K) ⨯ yOne.{u} N ⟶ _).sectionsAlgebra ⊤
  .ofBijective
    { toFun t := ⟨regularFunctionRule hζ hN k t, mem_weakArithmeticForms.mpr
        (isWeakArithmeticForm_regularFunctionRule hζ hN k t)⟩
      map_add' s t := Subtype.ext (regularFunctionRule_add hζ hN s t)
      map_smul' c t := Subtype.ext (regularFunctionRule_smul hζ hN c t) }
    ⟨fun _ _ h ↦ regularFunctionRule_injective hζ hN k (congrArg Subtype.val h), fun f ↦
      have ⟨t, ht, _⟩ := (mem_weakArithmeticForms.mp f.property).existsUnique_regularFunctionRule_eq
        hζ hN
      ⟨t, Subtype.ext ht⟩⟩

/-- The weak arithmetic modular form attached to `t` is the rule of `t`. -/
@[simp]
theorem coe_regularFunctionEquivWeakArithmeticForms_apply (t : Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤)) :
    (regularFunctionEquivWeakArithmeticForms hζ hN k t : ∀ A : CommAlgCat.{u} K,
      MuMarkedWeierstrassCurve A N → A) = regularFunctionRule hζ hN k t :=
  (rfl)

/-- The rule of the regular function attached to a weak arithmetic modular form is that form. -/
@[simp]
theorem regularFunctionRule_regularFunctionEquivWeakArithmeticForms_symm
    (f : weakArithmeticForms K N k) :
    regularFunctionRule hζ hN k ((regularFunctionEquivWeakArithmeticForms hζ hN k).symm f) = f := by
  rw [← coe_regularFunctionEquivWeakArithmeticForms_apply, LinearEquiv.apply_symm_apply]

end TauCeti
