/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.TateNormalForm
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.WeakArithmeticForm
public import TauCeti.AlgebraicGeometry.Scheme.SectionValue

/-!
# Weak arithmetic modular forms are regular functions on `Y₁(N)`

Let `K` be a commutative ring with a primitive section `ζ` of `μ_N`, for `N ≥ 4`. This file
identifies the weak arithmetic modular forms of weight `k` on `Γ₁(N)` over `K`
(`TauCeti.IsWeakArithmeticForm`) with the regular functions on the scheme
`Y₁(N)_K = Spec K × Y₁(N)`.

Every `μ_N`-marked curve `X` over a `K`-algebra `A` has a unique Tate normal form. It gives a change
of variables `C`, with scale `u`, and an `A`-point `x` of `Y₁(N)_K`. A regular function `t` on
`Y₁(N)_K` defines the rule

`X ↦ u ^ k * t(x)` (`TauCeti.ofRegularFunction`),

which is a weak arithmetic modular form of weight `k`. The main result
`TauCeti.IsWeakArithmeticForm.existsUnique_ofRegularFunction_eq` says that every weak arithmetic
modular form of weight `k` is the rule of exactly one `t`. The reason is that `Y₁(N)_K` is affine,
`Y₁(N)_K = Spec R`: a form has a value `t ∈ R` at the marked curve of the tautological `R`-point,
and since every marked curve is, up to a change of variables, a base change of that one, `t`
determines the form.

The correspondence depends on the trivialization of the invariant differentials by the Tate normal
form: the rule of `t = 1` in weight `k` takes the value `1` at every Tate normal form.

## Main definitions

* `TauCeti.MuMarkedWeierstrassCurve.toProdYOnePoint`: the point of `Y₁(N)_K` given by a marked curve
  over a `K`-algebra.
* `TauCeti.ofRegularFunction`: the rule of weight `k` of a regular function.
* `TauCeti.regularFunctionEquivWeakArithmeticForms`: the additive isomorphism from the regular
  functions on `Y₁(N)_K` to the weak arithmetic modular forms of weight `k`.

## Main results

* `TauCeti.isWeakArithmeticForm_ofRegularFunction`: the rule of a regular function is a weak
  arithmetic modular form.
* `TauCeti.IsWeakArithmeticForm.existsUnique_ofRegularFunction_eq`: every weak arithmetic modular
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
theorem toProdYOnePoint_smul (C : VariableChange A) (X : MuMarkedWeierstrassCurve A N) :
    (C • X).toProdYOnePoint hζ hN = X.toProdYOnePoint hζ hN := by
  ext1 <;> simp

/-- The change of variables to Tate normal form, for the pullbacks of a section `ζ` over `K`,
commutes with homomorphisms of `K`-algebras. -/
theorem toTateNormalForm_map_algHom (φ : A →ₐ[K] B) (X : MuMarkedWeierstrassCurve A N) :
    (X.map (φ : A →+* B)).toTateNormalForm (hζ.pullback (Spec.map (CommRingCat.ofHom
      (algebraMap K B)))) hN = (X.toTateNormalForm (hζ.pullback (Spec.map (CommRingCat.ofHom
        (algebraMap K A)))) hN).map (φ : A →+* B) :=
  (toTateNormalForm_congr _ hN (muSectionPullback_algebraMap ζ φ).symm _).trans
    (toTateNormalForm_map (hζ.pullback _) hN _ X)

/-- The point of `Y₁(N)_K` given by a marked curve commutes with homomorphisms of `K`-algebras. -/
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
noncomputable def ofRegularFunction (k : ℤ) (t : Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤))
    (A : CommAlgCat.{u} K) (X : MuMarkedWeierstrassCurve A N) : A :=
  ↑((X.toTateNormalForm (hζ.pullback (Spec.map (CommRingCat.ofHom (algebraMap K A)))) hN).u ^ k) *
    (X.toProdYOnePoint hζ hN).sectionValue t

/-- The defining formula of the rule of a regular function. -/
theorem ofRegularFunction_apply (t : Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤))
    (A : CommAlgCat.{u} K) (X : MuMarkedWeierstrassCurve A N) :
    ofRegularFunction hζ hN k t A X = ↑((X.toTateNormalForm (hζ.pullback (Spec.map
      (CommRingCat.ofHom (algebraMap K A)))) hN).u ^ k) *
        (X.toProdYOnePoint hζ hN).sectionValue t :=
  (rfl)

/-- At the marked curve of an `A`-point of `Y₁(N)`, the rule of `t` takes the value of `t` at that
point, in every weight. -/
@[simp]
theorem ofRegularFunction_ofYOnePoint (t : Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤))
    (A : CommAlgCat.{u} K) (f : Spec (.of A) ⟶ yOne.{u} N) :
    ofRegularFunction hζ hN k t A (ofYOnePoint (hζ.pullback (Spec.map
      (CommRingCat.ofHom (algebraMap K A)))) f) =
        (prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K A))) f).sectionValue t := by
  simp [ofRegularFunction_apply, VariableChange.one_def]

/-- Over `K` itself, the rule of `t` takes at the marked curve of a point of `Y₁(N)` the value of
`t` at that point. -/
@[simp]
theorem ofRegularFunction_ofYOnePoint_self (t : Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤))
    (f : Spec (.of K) ⟶ yOne.{u} N) :
    ofRegularFunction hζ hN k t (.of K K) (ofYOnePoint hζ f) =
      (prod.lift (𝟙 _) f).sectionValue t := by
  have h : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 _ := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  rw [← h, ← ofRegularFunction_ofYOnePoint hζ hN t (.of K K)]
  exact congrArg _ (ofYOnePoint_congr _ (by rw [h, muSectionPullback_id]) _)

/-- The rule of a sum of regular functions is the sum of the rules. -/
@[simp]
theorem ofRegularFunction_add (s t : Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤)) :
    ofRegularFunction hζ hN k (s + t) =
      ofRegularFunction hζ hN k s + ofRegularFunction hζ hN k t := by
  ext A X
  simp only [ofRegularFunction_apply, Pi.add_apply, Scheme.Hom.sectionValue_add, mul_add]

/-- The rule of a product of regular functions is the product of the rules, the weights adding. -/
theorem ofRegularFunction_mul (s t : Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤)) :
    ofRegularFunction hζ hN (k + l) (s * t) =
      ofRegularFunction hζ hN k s * ofRegularFunction hζ hN l t := by
  ext A X
  simp only [ofRegularFunction_apply, Pi.mul_apply, Scheme.Hom.sectionValue_mul, zpow_add,
    Units.val_mul]
  ring

/-- In weight zero, the rule of the function `1` is the constant rule `1`. -/
@[simp]
theorem ofRegularFunction_one :
    ofRegularFunction hζ hN 0 (1 : Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤)) = 1 := by
  ext A X
  simp [ofRegularFunction_apply, Scheme.Hom.sectionValue_one _ (Scheme.Hom.preimage_top _)]

/-- Multiplying a regular function by the constant function `c`, for `c : K`, multiplies its rule
by `c`. -/
theorem ofRegularFunction_const_mul (c : K) (t : Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤)) :
    ofRegularFunction hζ hN k ((prod.fst : Spec (.of K) ⨯ yOne.{u} N ⟶ _).appTop
      ((Scheme.ΓSpecIso (.of K)).inv c) * t) = c • ofRegularFunction hζ hN k t := by
  ext A X
  have hc : (X.toProdYOnePoint hζ hN).sectionValue
      ((prod.fst : Spec (.of K) ⨯ yOne.{u} N ⟶ _).appTop ((Scheme.ΓSpecIso (.of K)).inv c)) =
        algebraMap K A c :=
    (Scheme.Hom.sectionValue_app_ΓSpecIso_inv _ prod.fst c).trans <| by
      rw [X.toProdYOnePoint_fst hζ hN, Spec.preimage_map, CommRingCat.hom_ofHom]
  simp only [ofRegularFunction_apply, Pi.smul_apply, Scheme.Hom.sectionValue_mul, Algebra.smul_def]
  rw [hc]
  ring

/-- **The rule of a regular function is a weak arithmetic modular form** of weight `k`, for every
integer `k`. -/
theorem isWeakArithmeticForm_ofRegularFunction (k : ℤ) (t : Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤)) :
    IsWeakArithmeticForm k (ofRegularFunction hζ hN k t) where
  hasWeight A := hasWeight_iff.mpr fun C X ↦ by
    simp only [ofRegularFunction_apply, toTateNormalForm_variableChange, toProdYOnePoint_smul,
      VariableChange.mul_def, VariableChange.inv_def, mul_zpow, inv_zpow', Units.val_mul]
    ring
  apply_map {A B} φ X := by
    rw [ofRegularFunction_apply, toTateNormalForm_map_algHom hζ, toProdYOnePoint_map,
      Scheme.Hom.sectionValue_specMap_comp _ _ (Scheme.Hom.preimage_top _), ofRegularFunction_apply,
      map_mul]
    congr 1
    simp only [VariableChange.map, ← map_zpow, Units.coe_map]
    -- both sides are the image of `u ^ k` under `φ`, as a monoid homomorphism and as an algebra one
    rfl

/-! ### Every form is the rule of a regular function -/

variable (K N) in
omit [NeZero N] in
-- `Y₁(N)_K` is affine, so it is the spectrum of a `K`-algebra.
private theorem exists_isIso_specMap_eq : ∃ (R : CommAlgCat.{u} K)
    (e : Spec (.of R) ⟶ Spec (.of K) ⨯ yOne.{u} N),
      IsIso e ∧ e ≫ prod.fst = Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
  let Y : Scheme.{u} := Spec (.of K) ⨯ yOne.{u} N
  let α : K →+* Γ(Y, ⊤) := (Spec.preimage (Y.isoSpec.inv ≫ prod.fst)).hom
  let := α.toAlgebra
  exact ⟨.of K Γ(Y, ⊤), Y.isoSpec.inv, inferInstance, (Spec.map_preimage _).symm⟩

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
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (X.toProdYOnePoint hζ hN ≫ inv e)
  have hψe : Spec.map ψ ≫ e = X.toProdYOnePoint hζ hN := by simp [hψ]
  have hK : ψ.hom.comp (algebraMap K R) = algebraMap K A := by
    refine congrArg CommRingCat.Hom.hom (Spec.map_injective (?_ :
      Spec.map (CommRingCat.ofHom (algebraMap K R) ≫ ψ) =
        Spec.map (CommRingCat.ofHom (algebraMap K A))))
    rw [Spec.map_comp, ← he, reassoc_of% hψe, toProdYOnePoint_fst]
  -- the homomorphism of the point of `Y₁(N)_K` given by `X`, as a homomorphism of `K`-algebras
  let φ : R →ₐ[K] A := { ψ.hom with commutes' := fun c ↦ DFunLike.congr_fun hK c }
  refine ⟨φ, hψe, ?_⟩
  have hφ : Spec.map (CommRingCat.ofHom (φ : R →+* A)) ≫ e ≫ prod.snd =
      X.toYOnePoint (hζ.pullback (Spec.map (CommRingCat.ofHom (algebraMap K A)))) hN := by
    rw [← toProdYOnePoint_snd hζ, ← hψe, Category.assoc]
    -- the ring homomorphism underlying `φ` is `ψ`
    rfl
  rw [MuMarkedWeierstrassCurve.toTateNormalForm_smul, map_ofYOnePoint, hφ]
  exact ofYOnePoint_congr _ (muSectionPullback_algebraMap ζ φ) _

/-- **Weak arithmetic modular forms are regular functions on `Y₁(N)`.** Let `K` be a commutative
ring with a primitive section of `μ_N`, for `N ≥ 4`. Every weak arithmetic modular form of weight
`k` on `Γ₁(N)` over `K` is the rule of weight `k` of exactly one regular function on `Y₁(N)_K`. -/
theorem IsWeakArithmeticForm.existsUnique_ofRegularFunction_eq
    {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A}
    (hf : IsWeakArithmeticForm k f) : ∃! t, ofRegularFunction hζ hN k t = f := by
  obtain ⟨R, e, _, he⟩ := exists_isIso_specMap_eq K N
  have : IsIso e.appTop := inferInstanceAs (IsIso (e.app ⊤))
  have hbij : Function.Bijective (e.sectionValue (U := ⊤)) := by
    rw [funext e.sectionValue_top]
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).hom).comp
      (ConcreteCategory.bijective_of_isIso e.appTop)
  -- the universal marked curve
  let U : MuMarkedWeierstrassCurve R N := ofYOnePoint (hζ.pullback (Spec.map
    (CommRingCat.ofHom (algebraMap K R)))) (e ≫ prod.snd)
  have hU (t) : ofRegularFunction hζ hN k t R U = e.sectionValue t := by
    rw [ofRegularFunction_ofYOnePoint, ← he, ← prod.comp_lift, prod.lift_fst_snd, Category.comp_id]
  obtain ⟨t, ht⟩ := hbij.surjective (f R U)
  refine ⟨t, ?_, fun t' ht' ↦ hbij.injective (by rw [ht, ← hU, ht'])⟩
  ext A X
  obtain ⟨φ, hφ, hX⟩ := exists_map_ofYOnePoint_eq hζ hN he A X
  rw [ofRegularFunction_apply, ← hφ, Scheme.Hom.sectionValue_specMap_comp _ _
    (Scheme.Hom.preimage_top _), ht, (hf.hasWeight A).apply_of_smul_eq hX.symm, hf.apply_map]
  -- both sides are `u ^ k * φ (f R U)`
  rfl

/-- A regular function is determined by its rule of weight `k`. -/
theorem ofRegularFunction_injective (k : ℤ) :
    Function.Injective (ofRegularFunction (N := N) hζ hN k) := fun _ t h ↦
  have ht := isWeakArithmeticForm_ofRegularFunction hζ hN k t
  (ht.existsUnique_ofRegularFunction_eq hζ hN).unique h rfl

/-- **The weak arithmetic modular forms of weight `k` as regular functions on `Y₁(N)_K`**: the
additive isomorphism which sends a regular function to its rule of weight `k`, for `N ≥ 4`. It
carries multiplication by the constant function `c` to multiplication by `c`
(`TauCeti.ofRegularFunction_const_mul`). -/
noncomputable def regularFunctionEquivWeakArithmeticForms (k : ℤ) :
    Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤) ≃+ weakArithmeticForms K N k :=
  .mk' (.ofBijective (fun t ↦ (⟨ofRegularFunction hζ hN k t, mem_weakArithmeticForms.mpr
      (isWeakArithmeticForm_ofRegularFunction hζ hN k t)⟩ : weakArithmeticForms K N k))
    ⟨fun _ _ h ↦ ofRegularFunction_injective hζ hN k (congrArg Subtype.val h), fun f ↦
      have ⟨t, ht, _⟩ := (mem_weakArithmeticForms.mp f.property).existsUnique_ofRegularFunction_eq
        hζ hN
      ⟨t, Subtype.ext ht⟩⟩)
    fun s t ↦ Subtype.ext (ofRegularFunction_add hζ hN s t)

/-- The weak arithmetic modular form attached to `t` is the rule of `t`. -/
@[simp]
theorem coe_regularFunctionEquivWeakArithmeticForms_apply (t : Γ(Spec (.of K) ⨯ yOne.{u} N, ⊤)) :
    (regularFunctionEquivWeakArithmeticForms hζ hN k t : ∀ A : CommAlgCat.{u} K,
      MuMarkedWeierstrassCurve A N → A) = ofRegularFunction hζ hN k t :=
  (rfl)

/-- The rule of the regular function attached to a weak arithmetic modular form is that form. -/
@[simp]
theorem ofRegularFunction_regularFunctionEquivWeakArithmeticForms_symm
    (f : weakArithmeticForms K N k) :
    ofRegularFunction hζ hN k ((regularFunctionEquivWeakArithmeticForms hζ hN k).symm f) = f := by
  rw [← coe_regularFunctionEquivWeakArithmeticForms_apply, AddEquiv.apply_symm_apply]

end TauCeti
