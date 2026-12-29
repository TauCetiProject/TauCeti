/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange
public import TauCeti.CategoryTheory.Linear.Conj
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Retract
public import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Divisibility
import TauCeti.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Coefficient homomorphisms of abelian varieties

For a commutative ring `R`, `CoefficientHom R A B` is the tensor product over `ℤ` of `R`
with the additive group of homomorphisms of abelian varieties. Composition extends the native
composition by bilinearity. In particular `CoefficientHom ℚ A B` is the rational Hom space,
and every rational homomorphism admits an integral numerator with one nonzero denominator.

On endomorphisms, this composition agrees with multiplication in the tensor product algebra,
in the convention that the right-hand factor acts first. See Kisin, Madapusi Pera and Shin,
[*Honda–Tate theory for Shimura varieties*, §2.1.3](https://math.berkeley.edu/~swshin/HT.pdf)
for the use of the units of the rational endomorphism algebra. Extension of the ground field
is injective on homomorphisms with coefficients in every `R`
(`AbelianVariety.CoefficientHom.baseChange_injective`); in particular it gives an injective
`ℚ`-algebra map `End⁰(A) → End⁰(A_L)` (`AbelianVariety.End0.baseChange`,
`AbelianVariety.End0.baseChange_injective`).

The `R`-linear category `WithCoefficients R K` uses these Hom spaces, so invertible
coefficient homomorphisms are isomorphisms in the usual categorical sense. Over a localization
of `ℤ`, an integral homomorphism becomes invertible exactly when it has a two-sided integral
inverse up to multiplication by a common denominator. Likewise `B` is a retract of `A` in
that category exactly when there are integral homomorphisms `f : B ⟶ A` and `r : A ⟶ B` with
`f ≫ r` multiplication by a denominator. A homomorphism that is invertible with coefficients in `R`
(`AbelianVariety.coefficientIso`) identifies the endomorphism algebras with coefficients in `R`
(`AbelianVariety.coefficientEndAlgEquiv`).
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u v

variable {K : Type u} [Field K]

open scoped Hom nonZeroDivisors

/-- Homomorphisms of abelian varieties with coefficients in `R`. The homomorphism group is
reindexed additively before tensoring, since the native pointwise group law is multiplicative. -/
abbrev CoefficientHom (R : Type v) [CommRing R] (A B : AbelianVariety K) :=
  R ⊗[ℤ] Additive (A ⟶ B)

/-- The rational endomorphism algebra of an abelian variety. -/
abbrev End0 (A : AbelianVariety K) := ℚ ⊗[ℤ] End A

namespace CoefficientHom

variable {R : Type v} [CommRing R]
variable {A B C D : AbelianVariety K}

noncomputable section

/-- Regard a native homomorphism as a homomorphism with coefficients via `f ↦ 1 ⊗ f`. -/
def ofHom (R : Type v) [CommRing R] (f : A ⟶ B) : CoefficientHom R A B :=
  1 ⊗ₜ[ℤ] Additive.ofMul f

/-- The coefficient homomorphism associated to an integral homomorphism is its tensor with one. -/
lemma ofHom_def (f : A ⟶ B) :
    ofHom R f = 1 ⊗ₜ[ℤ] Additive.ofMul f := (rfl)

/-- The identity for composition of coefficient homomorphisms. -/
def id (R : Type v) [CommRing R] (A : AbelianVariety K) : CoefficientHom R A A :=
  ofHom R (𝟙 A)

/-- The coefficient identity is induced by the identity of the abelian variety. -/
@[simp] lemma ofHom_id (A : AbelianVariety K) :
    ofHom R (𝟙 A) = id R A := (rfl)

/-- The pointwise identity in the integral homomorphism group maps to zero. -/
@[simp] lemma ofHom_one : ofHom R (1 : A ⟶ B) = 0 := by
  rw [ofHom_def, ofMul_one, tmul_zero]

/-- The pointwise group law on native homomorphisms becomes addition. -/
@[simp] lemma ofHom_mul (f g : A ⟶ B) : ofHom R (f * g) = ofHom R f + ofHom R g := by
  simp only [ofHom_def, ofMul_mul, tmul_add]

/-- Pointwise integer powers of native homomorphisms become integer multiples. -/
@[simp] lemma ofHom_zpow (f : A ⟶ B) (n : ℤ) : ofHom R (f ^ n) = n • ofHom R f := by
  rw [ofHom_def, ofHom_def, ofMul_zpow, tmul_smul]

/-- Finite pointwise products of native homomorphisms become sums. -/
@[simp] lemma ofHom_finset_prod {ι : Type*} (s : Finset ι) (f : ι → (A ⟶ B)) :
    ofHom R (∏ i ∈ s, f i) = ∑ i ∈ s, ofHom R (f i) := by
  simp only [ofHom_def, ofMul_prod, tmul_sum]

/-- The multiplication-by-integer map corresponds to that integer times the coefficient
identity. -/
@[simp] lemma ofHom_mulBy (A : AbelianVariety K) (n : ℤ) :
    ofHom R (mulBy A n) = n • id R A := by
  rw [mulBy_eq_zpow, ofHom_def, ofMul_zpow, tmul_smul, id, ofHom_def]

/-- Multiplying the image of an integral homomorphism by a coefficient gives the corresponding
pure tensor. -/
lemma smul_ofHom (r : R) (f : A ⟶ B) : r • ofHom R f = r ⊗ₜ[ℤ] Additive.ofMul f := by
  rw [ofHom_def, smul_tmul', smul_eq_mul, mul_one]

private def integralComp :
    Additive (A ⟶ B) →ₗ[ℤ] Additive (B ⟶ C) →ₗ[ℤ] Additive (A ⟶ C) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun f => (MonoidHom.toAdditive (Hom.leftComp C f.toMul)).toIntLinearMap
      map_zero' := LinearMap.ext fun g => by
        simp only [AddMonoidHom.coe_toIntLinearMap, MonoidHom.coe_toAdditive, Function.comp_apply,
          toMul_zero, Hom.leftComp_apply, Hom.one_comp, ofMul_one, LinearMap.zero_apply]
      map_add' f g := LinearMap.ext fun h => by
        simp only [LinearMap.add_apply, AddMonoidHom.coe_toIntLinearMap, MonoidHom.coe_toAdditive,
          Function.comp_apply, toMul_add, Hom.leftComp_apply, Hom.mul_comp, ofMul_mul] }

/-- Compose coefficient homomorphisms in categorical order, extending the native composition
linearly in both arguments. -/
def comp : CoefficientHom R A B →ₗ[R] CoefficientHom R B C →ₗ[R] CoefficientHom R A C :=
  TensorProduct.curry <|
    (TensorProduct.lift integralComp).baseChange R ∘ₗ
      (AlgebraTensorModule.distribBaseChange ℤ R
        (Additive (A ⟶ B)) (Additive (B ⟶ C))).symm.toLinearMap

/-- Composition on pure tensors multiplies the coefficients and composes the homomorphisms. -/
@[simp] lemma comp_tmul (r s : R) (f : A ⟶ B) (g : B ⟶ C) :
    comp (r ⊗ₜ[ℤ] Additive.ofMul f) (s ⊗ₜ[ℤ] Additive.ofMul g) =
      (r * s) ⊗ₜ[ℤ] Additive.ofMul (f ≫ g) := by
  simp only [comp, TensorProduct.curry_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    AlgebraTensorModule.distribBaseChange_symm_tmul, LinearMap.baseChange_tmul,
    TensorProduct.lift.tmul, integralComp, AddMonoidHom.coe_toIntLinearMap,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, MonoidHom.coe_toAdditive, Function.comp_apply,
    toMul_ofMul, Hom.leftComp_apply]

/-- The coefficient inclusion preserves native composition. -/
@[simp] lemma comp_ofHom (f : A ⟶ B) (g : B ⟶ C) :
    comp (ofHom R f) (ofHom R g) = ofHom R (f ≫ g) := by
  simp [ofHom_def]

/-- The coefficient identity is a left identity for composition. -/
@[simp] lemma id_comp (f : CoefficientHom R A B) : comp (id R A) f = f := by
  have h : comp (id R A) = (LinearMap.id : CoefficientHom R A B →ₗ[R] _) := by
    apply AlgebraTensorModule.ext
    intro r g
    simpa [id, ofHom_def] using comp_tmul (1 : R) r (𝟙 A) g.toMul
  exact LinearMap.congr_fun h f

/-- The coefficient identity is a right identity for composition. -/
@[simp] lemma comp_id (f : CoefficientHom R A B) : comp f (id R B) = f := by
  have h : (comp (R := R) (A := A) (B := B)).flip (id R B) =
      (LinearMap.id : CoefficientHom R A B →ₗ[R] _) := by
    apply AlgebraTensorModule.ext
    intro r g
    simpa [id, ofHom_def] using comp_tmul r (1 : R) g.toMul (𝟙 B)
  exact LinearMap.congr_fun h f

/-- Composition of coefficient homomorphisms is associative. -/
lemma comp_assoc (f : CoefficientHom R A B) (g : CoefficientHom R B C)
    (h : CoefficientHom R C D) :
    comp (comp f g) h = comp f (comp g h) := by
  induction f using TensorProduct.inductionOn with
  | tmul r f =>
    induction g using TensorProduct.inductionOn with
    | tmul s g =>
      induction h using TensorProduct.inductionOn with
      | tmul t h =>
        obtain ⟨f, rfl⟩ := Additive.ofMul.surjective f
        obtain ⟨g, rfl⟩ := Additive.ofMul.surjective g
        obtain ⟨h, rfl⟩ := Additive.ofMul.surjective h
        simp [mul_assoc, Category.assoc]
      | add h h' hh hh' => simp [hh, hh']
    | add g g' hg hg' => simp [hg, hg']
  | add f f' hf hf' => simp [hf, hf']

/-- Self-homomorphisms with coefficients identify with the scalar extension of the native
endomorphism ring. -/
def endEquiv (R : Type v) [CommRing R] (A : AbelianVariety K) :
    CoefficientHom R A A ≃ₗ[R] R ⊗[ℤ] End A :=
  AlgebraTensorModule.congr (.refl R R)
    ({ toFun := fun f => End.ofHom f.toMul
       invFun := fun x => Additive.ofMul x.toHom
       left_inv := fun f => by simp
       right_inv := fun x => by simp
       map_add' := fun f g => End.toHom_injective (by simp) } :
      Additive (A ⟶ A) ≃+ End A).toIntLinearEquiv

/-- The endomorphism comparison maps a pure tensor by its native endomorphism. -/
@[simp] lemma endEquiv_tmul (r : R) (f : A ⟶ A) :
    endEquiv R A (r ⊗ₜ[ℤ] Additive.ofMul f) = r ⊗ₜ[ℤ] End.ofHom f := by
  simp only [endEquiv, AlgebraTensorModule.congr_tmul]
  rfl

/-- The self-Hom comparison sends an integral endomorphism to its canonical scalar extension. -/
@[simp] lemma endEquiv_ofHom (f : A ⟶ A) :
    endEquiv R A (ofHom R f) =
      (Algebra.TensorProduct.includeRight : End A →ₐ[ℤ] R ⊗[ℤ] End A) (End.ofHom f) := by
  rw [ofHom_def, endEquiv_tmul, Algebra.TensorProduct.includeRight_apply]

/-- The coefficient identity corresponds to the unit of the endomorphism algebra. -/
@[simp] lemma endEquiv_id (A : AbelianVariety K) :
    endEquiv R A (id R A) = 1 := by
  rw [id, ofHom_def, endEquiv_tmul, ← End.toHom_one, End.ofHom_toHom]
  rfl

/-- The coefficient composition corresponds to multiplication in the endomorphism algebra,
with the second morphism multiplying on the left. -/
@[simp] lemma endEquiv_comp (f g : CoefficientHom R A A) :
    endEquiv R A (comp f g) = endEquiv R A g * endEquiv R A f := by
  let : Semiring (R ⊗[ℤ] End A) := inferInstance
  induction f using TensorProduct.inductionOn with
  | tmul r f =>
    induction g using TensorProduct.inductionOn with
    | tmul s g =>
      obtain ⟨f, rfl⟩ := Additive.ofMul.surjective f
      obtain ⟨g, rfl⟩ := Additive.ofMul.surjective g
      simp [Algebra.TensorProduct.tmul_mul_tmul, End.ofHom_comp, mul_comm r s]
    | add g g' hg hg' =>
      simp only [map_add, hg, hg', add_mul]
  | add f f' hf hf' =>
    simp only [map_add, LinearMap.add_apply, hf, hf', mul_add]

/-- The inverse endomorphism comparison sends the canonical image of an integral endomorphism
to that endomorphism. -/
@[simp] lemma endEquiv_symm_one_tmul (f : A ⟶ A) :
    (endEquiv R A).symm (1 ⊗ₜ[ℤ] End.ofHom f) = ofHom R f := by
  rw [LinearEquiv.symm_apply_eq, endEquiv_ofHom, Algebra.TensorProduct.includeRight_apply]

/-- The inverse endomorphism comparison sends the unit to the coefficient identity. -/
@[simp] lemma endEquiv_symm_one (A : AbelianVariety K) :
    (endEquiv R A).symm 1 = id R A := by
  rw [LinearEquiv.symm_apply_eq, endEquiv_id]

/-- The inverse endomorphism comparison turns multiplication into composition, with the
left factor acting second. -/
@[simp] lemma endEquiv_symm_mul (x y : R ⊗[ℤ] End A) :
    (endEquiv R A).symm (x * y) = comp ((endEquiv R A).symm y) ((endEquiv R A).symm x) := by
  rw [LinearEquiv.symm_apply_eq, endEquiv_comp, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- `n • α` is the canonical image of an integral endomorphism `a` exactly when `n` times the
self-homomorphism of `α` is `a`. -/
lemma one_tmul_ofHom_eq_zsmul_iff {n : ℤ} {α : R ⊗[ℤ] End A} {a : A ⟶ A} :
    (1 : R) ⊗ₜ[ℤ] End.ofHom a = n • α ↔ n • (endEquiv R A).symm α = ofHom R a := by
  rw [← (endEquiv R A).symm.injective.eq_iff, endEquiv_symm_one_tmul, map_zsmul, eq_comm]

/-- If `n • α` is the canonical image of an integral endomorphism `a`, then `n` times the
self-homomorphism of `α` is `a`. -/
lemma intCast_smul_endEquiv_symm_eq_ofHom {n : ℤ} {α : R ⊗[ℤ] End A} {a : A ⟶ A}
    (ha : (1 : R) ⊗ₜ[ℤ] End.ofHom a = n • α) :
    (n : R) • (endEquiv R A).symm α = ofHom R a := by
  rw [Int.cast_smul_eq_zsmul]
  exact one_tmul_ofHom_eq_zsmul_iff.mp ha

/-- If `n • α` is the canonical image of an integral endomorphism `a`, then `(m * n) • α` is the
image of the pointwise power `a ^ m`. -/
lemma one_tmul_ofHom_zpow {n : ℤ} {α : R ⊗[ℤ] End A} {a : A ⟶ A}
    (ha : (1 : R) ⊗ₜ[ℤ] End.ofHom a = n • α) (m : ℤ) :
    (1 : R) ⊗ₜ[ℤ] End.ofHom (a ^ m) = (m * n) • α := by
  apply (endEquiv R A).symm.injective
  rw [endEquiv_symm_one_tmul, ofHom_zpow, ← endEquiv_symm_one_tmul, ha, mul_smul, map_zsmul,
    map_zsmul, map_zsmul]

section Extend

variable {S : Type*} [CommRing S]

/-- Extend the coefficient ring along a ring homomorphism. The abelian varieties stay over
the same field. -/
def extend (φ : R →+* S) : CoefficientHom R A B →ₛₗ[φ] CoefficientHom S A B :=
  { TensorProduct.map φ.toIntAlgHom.toLinearMap (LinearMap.id :
      Additive (A ⟶ B) →ₗ[ℤ] Additive (A ⟶ B)) with
    map_smul' := fun r f => by
      induction f using TensorProduct.inductionOn with
      | tmul s f =>
        simp [smul_tmul', smul_eq_mul]
      | add f g hf hg =>
        simp only [LinearMap.toFun_eq_coe] at hf hg
        simp only [LinearMap.toFun_eq_coe, smul_add, map_add, hf, hg] }

/-- Extension of coefficients sends the scalar of a pure tensor through the ring map. -/
@[simp] lemma extend_tmul (φ : R →+* S) (r : R) (f : A ⟶ B) :
    extend φ (r ⊗ₜ[ℤ] Additive.ofMul f) = φ r ⊗ₜ[ℤ] Additive.ofMul f :=
  TensorProduct.map_tmul ..

/-- Extension of coefficients commutes with inclusion of native homomorphisms. -/
@[simp] lemma extend_ofHom (φ : R →+* S) (f : A ⟶ B) :
    extend φ (ofHom R f) = ofHom S f := by
  simp [ofHom_def]

/-- Extension of coefficients preserves identities. -/
@[simp] lemma extend_id (φ : R →+* S) (A : AbelianVariety K) :
    extend φ (id R A) = id S A :=
  extend_ofHom φ (𝟙 A)

/-- Extension of coefficients preserves composition. -/
@[simp] lemma extend_comp (φ : R →+* S) (f : CoefficientHom R A B) (g : CoefficientHom R B C) :
    extend φ (comp f g) = comp (extend φ f) (extend φ g) := by
  induction f using TensorProduct.inductionOn with
  | tmul r f =>
    induction g using TensorProduct.inductionOn with
    | tmul s g =>
      obtain ⟨f, rfl⟩ := Additive.ofMul.surjective f
      obtain ⟨g, rfl⟩ := Additive.ofMul.surjective g
      simp
    | add g g' hg hg' => simp [hg, hg']
  | add f f' hf hf' => simp [hf, hf']

end Extend

section FieldBaseChange

variable (L : Type u) [Field L] [Algebra K L]

/-- Base change of the ground field on coefficient homomorphisms. This is `R`-linear and is
induced by base change on the integral homomorphism groups. -/
def baseChange : CoefficientHom R A B →ₗ[R] CoefficientHom R (A.baseChange L) (B.baseChange L) :=
  (MonoidHom.toAdditive (Hom.baseChangeMonoidHom A B L)).toIntLinearMap.baseChange R

/-- Base change of the field applies to the integral homomorphism in a pure tensor. -/
@[simp] lemma baseChange_tmul (r : R) (f : A ⟶ B) :
    baseChange L (r ⊗ₜ[ℤ] Additive.ofMul f) = r ⊗ₜ[ℤ] Additive.ofMul (Hom.baseChange f L) := by
  simp only [baseChange, LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap,
    MonoidHom.coe_toAdditive, Function.comp_apply, toMul_ofMul, Hom.baseChangeMonoidHom_apply]

/-- Base change commutes with inclusion of native homomorphisms. -/
@[simp] lemma baseChange_ofHom (f : A ⟶ B) :
    baseChange L (ofHom R f) = ofHom R (Hom.baseChange f L) := by
  simp [ofHom_def]

/-- Base change of the field preserves the coefficient identity. -/
@[simp] lemma baseChange_id (A : AbelianVariety K) :
    baseChange L (id R A) = id R (A.baseChange L) := by
  simpa only [Hom.baseChange_id, ofHom_id] using
    baseChange_ofHom (R := R) L (𝟙 A)

/-- Base change of the field preserves composition of coefficient homomorphisms. -/
@[simp] lemma baseChange_comp (f : CoefficientHom R A B) (g : CoefficientHom R B C) :
    baseChange L (comp f g) = comp (baseChange L f) (baseChange L g) := by
  induction f using TensorProduct.inductionOn with
  | tmul r f =>
    induction g using TensorProduct.inductionOn with
    | tmul s g =>
      obtain ⟨f, rfl⟩ := Additive.ofMul.surjective f
      obtain ⟨g, rfl⟩ := Additive.ofMul.surjective g
      simp
    | add g g' hg hg' => simp [hg, hg']
  | add f f' hf hf' => simp [hf, hf']

/-- The coefficient Hom base-change map on self-homomorphisms agrees with the extension of
the native endomorphism-ring map. -/
@[simp] lemma endEquiv_baseChange (f : CoefficientHom R A A) :
    endEquiv R (A.baseChange L) (baseChange L f) =
      Algebra.TensorProduct.map (AlgHom.id R R) (End.baseChange A L).toIntAlgHom
        (endEquiv R A f) := by
  induction f using TensorProduct.inductionOn with
  | tmul r f =>
    obtain ⟨f, rfl⟩ := Additive.ofMul.surjective f
    simp
  | add f g hf hg => simp [hf, hg]

/-- **Extension of the ground field is injective on coefficient homomorphisms**, for every
coefficient ring `R`. The map `Hom(A, B) → Hom(A_L, B_L)` is injective
(`AbelianVariety.Hom.baseChange_injective`), and its cokernel is torsion-free, that is, flat over
`ℤ`, since divisibility of homomorphisms descends along `L / K`
(`AbelianVariety.zpow_mem_range_baseChangeMonoidHom_iff`). So the map stays injective after
tensoring with any `R`. -/
theorem baseChange_injective :
    Function.Injective (baseChange (R := R) (A := A) (B := B) L) := by
  let φ := (MonoidHom.toAdditive (Hom.baseChangeMonoidHom A B L)).toIntLinearMap
  have hφ : Function.Injective φ := by
    rw [AddMonoidHom.coe_toIntLinearMap, MonoidHom.coe_toAdditive, Equiv.comp_injective,
      Equiv.injective_comp]
    simpa only [Function.Injective, Hom.baseChangeMonoidHom_apply] using
      Hom.baseChange_injective A B L
  have : Module.IsTorsionFree ℤ (_ ⧸ φ.range) :=
    Submodule.isTorsionFree_quotient_iff.mpr fun n g hn hg ↦
      (zpow_mem_range_baseChangeMonoidHom_iff L hn.ne_zero (g := g.toMul)).mp hg
  rw [baseChange, LinearMap.baseChange_eq_lTensor]
  exact LinearMap.lTensor_injective_of_exact_of_flat φ.range.mkQ φ.range.mkQ_surjective φ hφ
    φ.exact_map_mkQ_range R

/-- Extension of the ground field cancels from an equation of coefficient homomorphisms
(`AbelianVariety.CoefficientHom.baseChange_injective`). -/
@[simp]
theorem baseChange_inj {f g : CoefficientHom R A B} :
    baseChange L f = baseChange L g ↔ f = g :=
  (baseChange_injective L).eq_iff

end FieldBaseChange

/-- Coefficient homomorphisms for a rational algebra are obtained equally by extending the
rational Hom space. -/
def ratTensorEquiv (R : Type v) [CommRing R] [Algebra ℚ R] (A B : AbelianVariety K) :
    (R ⊗[ℚ] CoefficientHom ℚ A B) ≃ₗ[R] CoefficientHom R A B :=
  AlgebraTensorModule.cancelBaseChange ℤ ℚ R R (Additive (A ⟶ B))

/-- The comparison of coefficient Hom spaces multiplies the two scalar factors. -/
@[simp] lemma ratTensorEquiv_tmul [Algebra ℚ R] (r : R) (q : ℚ) (f : A ⟶ B) :
    ratTensorEquiv R A B (r ⊗ₜ[ℚ] (q ⊗ₜ[ℤ] Additive.ofMul f)) =
      (q • r) ⊗ₜ[ℤ] Additive.ofMul f :=
  AlgebraTensorModule.cancelBaseChange_tmul ..

/-- Every homomorphism with localized coefficients has a single denominator in the
localizing submonoid. -/
theorem exists_zsmul_eq_ofHom_of_isLocalization [Algebra ℤ R] (S : Submonoid ℤ)
    [IsLocalization S R] (f : CoefficientHom R A B) :
    ∃ (n : S) (g : A ⟶ B), (n : ℤ) • f = ofHom R g := by
  -- The tensor product uses the canonical integer action, while a localization can supply its own.
  cases Subsingleton.elim (inferInstance : Algebra ℤ R) (Ring.toIntAlgebra R)
  obtain ⟨⟨g, n⟩, h⟩ := IsLocalizedModule.surj S
    (TensorProduct.mk ℤ R (Additive (A ⟶ B)) 1) f
  exact ⟨n, g.toMul, h⟩

/-- Every rational homomorphism has a single nonzero integer denominator. -/
theorem exists_zsmul_eq_ofHom (f : CoefficientHom ℚ A B) :
    ∃ (n : ℤ) (g : A ⟶ B), n ≠ 0 ∧ n • f = ofHom ℚ g := by
  obtain ⟨n, g, h⟩ := exists_zsmul_eq_ofHom_of_isLocalization ℤ⁰ f
  exact ⟨n, g, nonZeroDivisors.ne_zero n.property, h⟩

/-- Two integral homomorphisms have the same localized image exactly when a common
exponent in the localizing submonoid makes them equal in the pointwise group law. -/
theorem ofHom_eq_iff_exists_zpow_eq [Algebra ℤ R] (S : Submonoid ℤ) [IsLocalization S R]
    {f g : A ⟶ B} :
    ofHom R f = ofHom R g ↔ ∃ n : S, f ^ (n : ℤ) = g ^ (n : ℤ) := by
  cases Subsingleton.elim (inferInstance : Algebra ℤ R) (Ring.toIntAlgebra R)
  rw [ofHom_def, ofHom_def, ← TensorProduct.mk_apply, ← TensorProduct.mk_apply,
    IsLocalizedModule.eq_iff_exists S (TensorProduct.mk ℤ R (Additive (A ⟶ B)) 1)]
  simp only [Submonoid.smul_def, ← ofMul_zpow, Additive.ofMul.injective.eq_iff]

/-- Two integral homomorphisms have the same rational homomorphism exactly when some nonzero
integer power of the first agrees with the same power of the second, i.e. when their quotient
is torsion in the pointwise homomorphism group. -/
theorem ofHom_eq_ofHom_iff {f g : A ⟶ B} :
    ofHom ℚ f = ofHom ℚ g ↔ ∃ n : ℤ, n ≠ 0 ∧ f ^ n = g ^ n := by
  rw [ofHom_eq_iff_exists_zpow_eq ℤ⁰]
  exact ⟨fun ⟨n, h⟩ ↦ ⟨n, nonZeroDivisors.ne_zero n.prop, h⟩,
    fun ⟨n, hn, h⟩ ↦ ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, h⟩⟩

end

end CoefficientHom

namespace End0

variable (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L]

/-- Extension of the ground field on rational endomorphism algebras, `End⁰(A) → End⁰(A_L)`: the
scalar extension to `ℚ` of `AbelianVariety.End.baseChange`. It corresponds to
`AbelianVariety.CoefficientHom.baseChange` for rational coefficients
(`AbelianVariety.End0.baseChange_endEquiv`). -/
noncomputable def baseChange : End0 A →ₐ[ℚ] End0 (A.baseChange L) :=
  Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) (End.baseChange A L).toIntAlgHom

variable {A L}

/-- Extension of the ground field on a pure tensor of the rational endomorphism algebra. -/
@[simp]
lemma baseChange_tmul (q : ℚ) (x : End A) :
    baseChange A L (q ⊗ₜ[ℤ] x) = q ⊗ₜ[ℤ] End.baseChange A L x := by
  simp [baseChange]

/-- Extension of the ground field on rational endomorphism algebras agrees with extension of the
ground field on rational self-homomorphisms, under `AbelianVariety.CoefficientHom.endEquiv`. -/
lemma baseChange_endEquiv (f : CoefficientHom ℚ A A) :
    baseChange A L (CoefficientHom.endEquiv ℚ A f) =
      CoefficientHom.endEquiv ℚ (A.baseChange L) (CoefficientHom.baseChange L f) := by
  rw [baseChange, CoefficientHom.endEquiv_baseChange]

/-- **Extension of the ground field is injective on rational endomorphism algebras**: it is
`AbelianVariety.CoefficientHom.baseChange` for rational coefficients, which is injective
(`AbelianVariety.CoefficientHom.baseChange_injective`). -/
theorem baseChange_injective : Function.Injective (baseChange A L) := by
  refine Function.Injective.of_comp_right ?_ (CoefficientHom.endEquiv ℚ A).surjective
  simpa only [Function.comp_def, baseChange_endEquiv] using
    (CoefficientHom.endEquiv ℚ (A.baseChange L)).injective.comp
      (CoefficientHom.baseChange_injective L)

/-- Extension of the ground field cancels from an equation in the rational endomorphism
algebra. -/
@[simp]
theorem baseChange_inj {x y : End0 A} : baseChange A L x = baseChange A L y ↔ x = y :=
  baseChange_injective.eq_iff

end End0

/-- Abelian varieties over `K` with homomorphisms taken with coefficients in `R`. -/
@[ext]
structure WithCoefficients (R : Type v) [CommRing R] (K : Type u) [Field K] where
  /-- The underlying abelian variety over `K`. -/
  toAbelianVariety : AbelianVariety K

namespace WithCoefficients

variable {R : Type v} [CommRing R]

noncomputable section

instance : Category (WithCoefficients R K) where
  Hom A B := CoefficientHom R A.toAbelianVariety B.toAbelianVariety
  id A := CoefficientHom.id R A.toAbelianVariety
  comp f g := CoefficientHom.comp f g
  id_comp := CoefficientHom.id_comp
  comp_id := CoefficientHom.comp_id
  assoc f g h := CoefficientHom.comp_assoc f g h

instance : Preadditive (WithCoefficients R K) where
  homGroup A B := inferInstanceAs
    (AddCommGroup (CoefficientHom R A.toAbelianVariety B.toAbelianVariety))
  add_comp A B C f g h := by
    let c := CoefficientHom.comp (R := R) (A := A.toAbelianVariety)
      (B := B.toAbelianVariety) (C := C.toAbelianVariety)
    exact (c.flip h).map_add f g
  comp_add A B C f g h := by
    let c := CoefficientHom.comp (R := R) (A := A.toAbelianVariety)
      (B := B.toAbelianVariety) (C := C.toAbelianVariety)
    exact (c f).map_add g h

instance : Linear R (WithCoefficients R K) where
  homModule A B := inferInstanceAs
    (Module R (CoefficientHom R A.toAbelianVariety B.toAbelianVariety))
  smul_comp A B C r f g := by
    let c := CoefficientHom.comp (R := R) (A := A.toAbelianVariety)
      (B := B.toAbelianVariety) (C := C.toAbelianVariety)
    exact (c.flip g).map_smul r f
  comp_smul A B C f r g := by
    let c := CoefficientHom.comp (R := R) (A := A.toAbelianVariety)
      (B := B.toAbelianVariety) (C := C.toAbelianVariety)
    exact (c f).map_smul r g

/-- The hom-set of the coefficient category is the coefficient Hom space, with its
coefficient-module structure. -/
def homLinearEquiv (A B : WithCoefficients R K) :
    (A ⟶ B) ≃ₗ[R] CoefficientHom R A.toAbelianVariety B.toAbelianVariety :=
  LinearEquiv.refl R _

/-- The identity in the coefficient category corresponds to the coefficient identity. -/
@[simp] lemma homLinearEquiv_id (A : WithCoefficients R K) :
    homLinearEquiv A A (𝟙 A) = CoefficientHom.id R A.toAbelianVariety := (rfl)

/-- Composition in the coefficient category is bilinear extension of native composition. -/
@[simp] lemma homLinearEquiv_comp {A B C : WithCoefficients R K} (f : A ⟶ B) (g : B ⟶ C) :
    homLinearEquiv A C (f ≫ g) =
      CoefficientHom.comp (homLinearEquiv A B f) (homLinearEquiv B C g) := (rfl)

/-- The endomorphism algebra in the coefficient category is the scalar extension of the
native endomorphism ring. -/
def endAlgEquiv (A : WithCoefficients R K) :
    CategoryTheory.End A ≃ₐ[R] R ⊗[ℤ] End A.toAbelianVariety :=
  AlgEquiv.ofLinearEquiv (A₂ := R ⊗[ℤ] End A.toAbelianVariety)
    ((CategoryTheory.End.linearEquiv.trans (homLinearEquiv A A)).trans
      (CoefficientHom.endEquiv R A.toAbelianVariety))
    (fun f g => by exact CoefficientHom.endEquiv_comp g.asHom f.asHom)

/-- The endomorphism algebra comparison acts on a categorical endomorphism by viewing it
as a coefficient homomorphism. -/
@[simp] lemma endAlgEquiv_apply (A : WithCoefficients R K) (f : CategoryTheory.End A) :
    endAlgEquiv A f = CoefficientHom.endEquiv R A.toAbelianVariety
      (homLinearEquiv A A f.asHom) := (rfl)

/-- The inverse endomorphism algebra comparison sends a pure tensor `r ⊗ α` to the coefficient
endomorphism `r ⊗ α`. -/
@[simp] lemma endAlgEquiv_symm_tmul_asHom (A : WithCoefficients R K) (r : R)
    (α : End A.toAbelianVariety) :
    ((endAlgEquiv A).symm (r ⊗ₜ α)).asHom =
      (homLinearEquiv A A).symm (r ⊗ₜ Additive.ofMul α.toHom) := by
  rw [LinearEquiv.eq_symm_apply]
  apply (CoefficientHom.endEquiv R A.toAbelianVariety).injective
  rw [← endAlgEquiv_apply, AlgEquiv.apply_symm_apply, CoefficientHom.endEquiv_tmul,
    End.ofHom_toHom]

/-- Composition in the coefficient category of the morphisms corresponding to two coefficient
homomorphisms corresponds to their composite. This is the inverse form of
`AbelianVariety.WithCoefficients.homLinearEquiv_comp`. -/
@[reassoc (attr := simp)]
lemma homLinearEquiv_symm_comp {A B C : WithCoefficients R K}
    (f : CoefficientHom R A.toAbelianVariety B.toAbelianVariety)
    (g : CoefficientHom R B.toAbelianVariety C.toAbelianVariety) :
    (homLinearEquiv A B).symm f ≫ (homLinearEquiv B C).symm g =
      (homLinearEquiv A C).symm (CoefficientHom.comp f g) :=
  (LinearEquiv.eq_symm_apply _).2 (by
    rw [homLinearEquiv_comp, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])

/-- The coefficient identity corresponds to the identity in the coefficient category. -/
@[simp] lemma homLinearEquiv_symm_id (A : WithCoefficients R K) :
    (homLinearEquiv A A).symm (CoefficientHom.id R A.toAbelianVariety) = 𝟙 A :=
  (LinearEquiv.symm_apply_eq _).2 (homLinearEquiv_id A).symm

/-- Composing the coefficient endomorphism `r ⊗ α` of `⟨B⟩` with the images of native
homomorphisms `i : A ⟶ B` and `p : B ⟶ A` gives the coefficient endomorphism `r ⊗ (i ≫ α ≫ p)`
of `⟨A⟩`. -/
lemma endEquiv_homLinearEquiv_ofHom_comp_endAlgEquiv_symm_tmul_comp_ofHom
    {A B : AbelianVariety K} (i : A ⟶ B) (p : B ⟶ A) (r : R) (α : End B) :
    CoefficientHom.endEquiv R A (homLinearEquiv ⟨A⟩ ⟨A⟩
      ((homLinearEquiv ⟨A⟩ ⟨B⟩).symm (CoefficientHom.ofHom R i) ≫
        ((endAlgEquiv (⟨B⟩ : WithCoefficients R K)).symm (r ⊗ₜ α)).asHom ≫
          (homLinearEquiv ⟨B⟩ ⟨A⟩).symm (CoefficientHom.ofHom R p))) =
      r ⊗ₜ End.ofHom (i ≫ α.toHom ≫ p) := by
  rw [homLinearEquiv_comp, homLinearEquiv_comp, endAlgEquiv_symm_tmul_asHom]
  simp [CoefficientHom.ofHom_def]

/-- If every homomorphism `A ⟶ B` is zero, then so is every homomorphism `⟨A⟩ ⟶ ⟨B⟩` with
coefficients: the coefficient hom-set is a subsingleton. -/
lemma subsingleton_hom_of_forall_eq_one {A B : AbelianVariety K} (h : ∀ g : A ⟶ B, g = 1) :
    Subsingleton ((⟨A⟩ : WithCoefficients R K) ⟶ ⟨B⟩) :=
  have : Subsingleton (Additive (A ⟶ B)) :=
    ⟨fun a b ↦ Additive.toMul.injective ((h a.toMul).trans (h b.toMul).symm)⟩
  (homLinearEquiv _ _).injective.subsingleton

/-- A ring homomorphism extends coefficients functorially. -/
def extendFunctor {S : Type*} [CommRing S] (φ : R →+* S) :
    WithCoefficients R K ⥤ WithCoefficients S K where
  obj A := ⟨A.toAbelianVariety⟩
  map f := CoefficientHom.extend φ f
  map_id A := CoefficientHom.extend_id φ A.toAbelianVariety
  map_comp f g := CoefficientHom.extend_comp φ f g

/-- Extending the coefficient ring keeps the same underlying abelian variety. -/
@[simp] lemma extendFunctor_obj {S : Type*} [CommRing S] (φ : R →+* S)
    (A : WithCoefficients R K) : (extendFunctor φ).obj A = ⟨A.toAbelianVariety⟩ := (rfl)

/-- On Hom spaces the change-of-coefficients functor applies the ring map to the coefficients. -/
@[simp] lemma extendFunctor_map {S : Type*} [CommRing S] (φ : R →+* S)
    {A B : WithCoefficients R K} (f : A ⟶ B) : (extendFunctor φ).map f =
      eqToHom (extendFunctor_obj φ A) ≫
        (homLinearEquiv _ _).symm (CoefficientHom.extend φ (homLinearEquiv A B f)) ≫
        eqToHom (extendFunctor_obj φ B).symm :=
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Extension of the ground field defines a functor on abelian varieties with coefficient
homomorphisms. -/
def baseChangeFunctor (L : Type u) [Field L] [Algebra K L] :
    WithCoefficients R K ⥤ WithCoefficients R L where
  obj A := ⟨A.toAbelianVariety.baseChange L⟩
  map f := CoefficientHom.baseChange L f
  map_id A := CoefficientHom.baseChange_id L A.toAbelianVariety
  map_comp f g := CoefficientHom.baseChange_comp L f g

/-- The ground-field extension sends each object to the base change of its abelian variety. -/
@[simp] lemma baseChangeFunctor_obj (L : Type u) [Field L] [Algebra K L]
    (A : WithCoefficients R K) : (baseChangeFunctor L).obj A =
      ⟨A.toAbelianVariety.baseChange L⟩ := (rfl)

/-- On Hom spaces the field-extension functor acts by base change of the field. -/
@[simp] lemma baseChangeFunctor_map (L : Type u) [Field L] [Algebra K L]
    {A B : WithCoefficients R K} (f : A ⟶ B) : (baseChangeFunctor L).map f =
      eqToHom (baseChangeFunctor_obj L A) ≫
        (homLinearEquiv _ _).symm (CoefficientHom.baseChange L (homLinearEquiv A B f)) ≫
        eqToHom (baseChangeFunctor_obj L B).symm :=
  ((Category.id_comp _).trans (Category.comp_id _)).symm

end

end WithCoefficients

/-- The functor from native abelian varieties to abelian varieties with coefficient
homomorphisms sends each integral map to its tensor with one. -/
noncomputable def coefficientFunctor (R : Type v) [CommRing R] :
    AbelianVariety K ⥤ WithCoefficients R K where
  obj A := ⟨A⟩
  map f := CoefficientHom.ofHom R f
  map_id := CoefficientHom.ofHom_id
  map_comp f g := (CoefficientHom.comp_ofHom f g).symm

/-- The coefficient functor leaves the underlying abelian variety unchanged. -/
@[simp] lemma coefficientFunctor_obj (R : Type v) [CommRing R] (A : AbelianVariety K) :
    (coefficientFunctor R).obj A = ⟨A⟩ := (rfl)

/-- The coefficient functor sends a native morphism to its tensor with one. -/
@[simp] lemma coefficientFunctor_map (R : Type v) [CommRing R]
    {A B : AbelianVariety K} (f : A ⟶ B) : (coefficientFunctor R).map f =
      eqToHom (coefficientFunctor_obj R A) ≫
        (WithCoefficients.homLinearEquiv _ _).symm (CoefficientHom.ofHom R f) ≫
        eqToHom (coefficientFunctor_obj R B).symm :=
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- In the coefficient category, multiplication by an integer is that integer times the
identity morphism. -/
@[simp↓ high] lemma coefficientFunctor_map_mulBy (R : Type v) [CommRing R]
    (A : AbelianVariety K) (n : ℤ) :
    (coefficientFunctor R).map (mulBy A n) = n • 𝟙 ((coefficientFunctor R).obj A) :=
  CoefficientHom.ofHom_mulBy (R := R) A n

variable {A B : AbelianVariety K}

/-- The inverse of a unit lifting `n` cancels multiplication by `n` on an identity. -/
private lemma units_inv_smul_zsmul_id {R : Type v} [CommRing R] {n : ℤ} {r : Rˣ}
    (hr : (r : R) = n) (X : WithCoefficients R K) : r⁻¹ • (n • 𝟙 X) = 𝟙 X := by
  simpa only [Units.smul_def, hr, Int.cast_smul_eq_zsmul R] using inv_smul_smul r (𝟙 X)

/-- A homomorphism with a two-sided inverse up to multiplication by an integer becomes
invertible with coefficients in any commutative ring where that integer is a unit. -/
theorem isIso_coefficientFunctor_map_of_isUnit_of_comp_eq_mulBy_of_comp_eq_mulBy
    (R : Type v) [CommRing R]
    {f : A ⟶ B} {g : B ⟶ A} {n : ℤ} (hn : IsUnit (n : R))
    (hA : f ≫ g = mulBy A n) (hB : g ≫ f = mulBy B n) :
    IsIso ((coefficientFunctor R).map f) := by
  obtain ⟨r, hr⟩ := hn
  let F : AbelianVariety K ⥤ WithCoefficients R K := coefficientFunctor R
  refine ⟨⟨r⁻¹ • F.map g, ?_, ?_⟩⟩
  · rw [Linear.comp_units_smul, ← F.map_comp, hA, coefficientFunctor_map_mulBy,
      units_inv_smul_zsmul_id hr]
  · rw [Linear.units_smul_comp, ← F.map_comp, hB, coefficientFunctor_map_mulBy,
      units_inv_smul_zsmul_id hr]

/-- If `f ≫ r` is multiplication by an integer that is a unit in `R`, then `B` is a retract of
`A` with coefficients in `R`. -/
theorem nonempty_retract_coefficientFunctor_of_isUnit_of_comp_eq_mulBy (R : Type v) [CommRing R]
    {f : B ⟶ A} {r : A ⟶ B} {n : ℤ} (hn : IsUnit (n : R)) (h : f ≫ r = mulBy B n) :
    Nonempty (Retract ((coefficientFunctor R).obj B) ((coefficientFunctor R).obj A)) := by
  obtain ⟨u, hu⟩ := hn
  let F : AbelianVariety K ⥤ WithCoefficients R K := coefficientFunctor R
  refine ⟨⟨F.map f, u⁻¹ • F.map r, ?_⟩⟩
  rw [Linear.comp_units_smul, ← F.map_comp, h, coefficientFunctor_map_mulBy,
    units_inv_smul_zsmul_id hu]

/-- Transporting a mapped integral homomorphism to the coefficient objects gives its
native coefficient Hom image. -/
lemma eqToHom_coefficientFunctor_map_eq (R : Type v) [CommRing R] (f : A ⟶ B) :
    eqToHom (coefficientFunctor_obj R A).symm ≫ (coefficientFunctor R).map f ≫
      eqToHom (coefficientFunctor_obj R B) =
        (WithCoefficients.homLinearEquiv ⟨A⟩ ⟨B⟩).symm (CoefficientHom.ofHom R f) := by
  simp only [coefficientFunctor_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
    eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Morphisms between objects in the image of the coefficient functor are identified
linearly with the coefficient Hom space of the original abelian varieties. -/
noncomputable def coefficientFunctorHomLinearEquiv (R : Type v) [CommRing R]
    (A B : AbelianVariety K) :
    ((coefficientFunctor R).obj A ⟶ (coefficientFunctor R).obj B) ≃ₗ[R] CoefficientHom R A B :=
  (Linear.homCongr R (eqToIso (coefficientFunctor_obj R A))
    (eqToIso (coefficientFunctor_obj R B))).trans (WithCoefficients.homLinearEquiv ⟨A⟩ ⟨B⟩)

/-- The Hom comparison for the coefficient functor sends identities to coefficient identities. -/
@[simp] lemma coefficientFunctorHomLinearEquiv_id (R : Type v) [CommRing R]
    (A : AbelianVariety K) :
    coefficientFunctorHomLinearEquiv R A A (𝟙 ((coefficientFunctor R).obj A)) =
      CoefficientHom.id R A := by
  simp only [coefficientFunctorHomLinearEquiv, LinearEquiv.trans_apply, Linear.homCongr_apply,
    Category.comp_id, Iso.inv_hom_id]
  exact WithCoefficients.homLinearEquiv_id (⟨A⟩ : WithCoefficients R K)

/-- The Hom comparison for the coefficient functor takes categorical composition to
composition of coefficient homomorphisms. -/
@[simp] lemma coefficientFunctorHomLinearEquiv_comp (R : Type v) [CommRing R]
    {C : AbelianVariety K} (f : (coefficientFunctor R).obj A ⟶ (coefficientFunctor R).obj B)
    (g : (coefficientFunctor R).obj B ⟶ (coefficientFunctor R).obj C) :
    coefficientFunctorHomLinearEquiv R A C (f ≫ g) =
      CoefficientHom.comp (coefficientFunctorHomLinearEquiv R A B f)
        (coefficientFunctorHomLinearEquiv R B C g) := by
  simp only [coefficientFunctorHomLinearEquiv, LinearEquiv.trans_apply, Linear.homCongr_apply]
  rw [← WithCoefficients.homLinearEquiv_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Under the Hom comparison for the coefficient functor, a mapped integral homomorphism
is its tensor with one. -/
@[simp↓] lemma coefficientFunctorHomLinearEquiv_map (R : Type v) [CommRing R] (f : A ⟶ B) :
    coefficientFunctorHomLinearEquiv R A B ((coefficientFunctor R).map f) =
      CoefficientHom.ofHom R f := by
  simp only [coefficientFunctorHomLinearEquiv, LinearEquiv.trans_apply, Linear.homCongr_apply,
    eqToIso.inv, eqToIso.hom, Category.assoc, eqToHom_coefficientFunctor_map_eq,
    LinearEquiv.apply_symm_apply]

/-- An integral endomorphism maps to a unit of the scalar-extended endomorphism algebra
exactly when it becomes an isomorphism in the coefficient category. -/
theorem isUnit_includeRight_iff_isIso_coefficientFunctor_map (R : Type v) [CommRing R]
    {f : A ⟶ A} :
    IsUnit ((Algebra.TensorProduct.includeRight : End A →ₐ[ℤ] R ⊗[ℤ] End A) (End.ofHom f)) ↔
      IsIso ((coefficientFunctor R).map f) := by
  let X : WithCoefficients R K := ⟨A⟩
  let g : X ⟶ X := (WithCoefficients.homLinearEquiv X X).symm (CoefficientHom.ofHom R f)
  calc
    _ ↔ IsUnit (WithCoefficients.endAlgEquiv X (CategoryTheory.End.of g)) := by
      simp only [WithCoefficients.endAlgEquiv_apply, g, LinearEquiv.apply_symm_apply,
        CoefficientHom.endEquiv_ofHom]
    _ ↔ IsUnit (CategoryTheory.End.of g) := isUnit_map_iff _ _
    _ ↔ IsIso g := CategoryTheory.isUnit_iff_isIso _
    _ ↔ IsIso ((coefficientFunctor R).map f) := by
      dsimp only [g]
      rw [← eqToHom_coefficientFunctor_map_eq R f, isIso_comp_left_iff, isIso_comp_right_iff]

/-- A homomorphism that becomes invertible with coefficients in `R`, as an isomorphism
`⟨A⟩ ≅ ⟨B⟩` of the coefficient category `WithCoefficients R K`. Its underlying coefficient
homomorphism is `CoefficientHom.ofHom R f` (`AbelianVariety.homLinearEquiv_coefficientIso_hom`). -/
noncomputable def coefficientIso (R : Type v) [CommRing R] (f : A ⟶ B)
    [IsIso ((coefficientFunctor R).map f)] : (⟨A⟩ : WithCoefficients R K) ≅ ⟨B⟩ :=
  eqToIso (coefficientFunctor_obj R A).symm ≪≫ asIso ((coefficientFunctor R).map f) ≪≫
    eqToIso (coefficientFunctor_obj R B)

/-- The isomorphism `AbelianVariety.coefficientIso R f` is the coefficient homomorphism of `f`. -/
@[simp]
lemma homLinearEquiv_coefficientIso_hom (R : Type v) [CommRing R] (f : A ⟶ B)
    [IsIso ((coefficientFunctor R).map f)] :
    WithCoefficients.homLinearEquiv _ _ (coefficientIso R f).hom = CoefficientHom.ofHom R f := by
  simp only [coefficientIso, Iso.trans_hom, eqToIso.hom, asIso_hom,
    eqToHom_coefficientFunctor_map_eq, LinearEquiv.apply_symm_apply]

/-- A homomorphism `f` that becomes invertible with coefficients in `R` identifies the
endomorphism algebras with coefficients in `R`, by conjugation with
`AbelianVariety.coefficientIso R f`. -/
noncomputable def coefficientEndAlgEquiv (R : Type v) [CommRing R] (f : A ⟶ B)
    [IsIso ((coefficientFunctor R).map f)] : R ⊗[ℤ] End A ≃ₐ[R] R ⊗[ℤ] End B :=
  (WithCoefficients.endAlgEquiv ⟨A⟩).symm.trans
    (((coefficientIso R f).conjAlgEquiv R).trans (WithCoefficients.endAlgEquiv ⟨B⟩))

/-- `AbelianVariety.coefficientEndAlgEquiv R f` is conjugation by
`AbelianVariety.coefficientIso R f` on endomorphisms of the coefficient category. -/
lemma coefficientEndAlgEquiv_endAlgEquiv (R : Type v) [CommRing R] (f : A ⟶ B)
    [IsIso ((coefficientFunctor R).map f)] (x : CategoryTheory.End (⟨A⟩ : WithCoefficients R K)) :
    coefficientEndAlgEquiv R f (WithCoefficients.endAlgEquiv ⟨A⟩ x) =
      WithCoefficients.endAlgEquiv ⟨B⟩ ((coefficientIso R f).conjAlgEquiv R x) := by
  simp only [coefficientEndAlgEquiv, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]

/-- Over a localization of `ℤ` at `S`, multiplying by an element of `S` turns a morphism between
images of the coefficient functor into the image of an integral homomorphism. -/
private lemma exists_zsmul_eq_coefficientFunctor_map (R : Type v) [CommRing R] [Algebra ℤ R]
    (S : Submonoid ℤ) [IsLocalization S R]
    (φ : (coefficientFunctor R).obj A ⟶ (coefficientFunctor R).obj B) :
    ∃ (n : S) (f : A ⟶ B), (n : ℤ) • φ = (coefficientFunctor R).map f := by
  obtain ⟨n, f, h⟩ := CoefficientHom.exists_zsmul_eq_ofHom_of_isLocalization S
    (coefficientFunctorHomLinearEquiv R A B φ)
  exact ⟨n, f, (coefficientFunctorHomLinearEquiv R A B).injective (by
    rw [map_zsmul, h, coefficientFunctorHomLinearEquiv_map])⟩

/-- Over a localization of `ℤ` at `S`, integral homomorphisms with the same image under the
coefficient functor agree after raising to a power in `S`. -/
private lemma exists_zpow_eq_of_coefficientFunctor_map_eq (R : Type v) [CommRing R]
    [Algebra ℤ R] (S : Submonoid ℤ) [IsLocalization S R] {x y : A ⟶ B}
    (h : (coefficientFunctor R).map x = (coefficientFunctor R).map y) :
    ∃ d : S, x ^ (d : ℤ) = y ^ (d : ℤ) :=
  (CoefficientHom.ofHom_eq_iff_exists_zpow_eq (R := R) S).mp (by
    simpa only [coefficientFunctorHomLinearEquiv_map] using
      congrArg (coefficientFunctorHomLinearEquiv R A B) h)

/-- An integral homomorphism becomes invertible with localized coefficients exactly when another
integral homomorphism composes with it on both sides to multiplication by the same denominator. -/
theorem isIso_coefficientFunctor_map_iff_of_isLocalization (R : Type v) [CommRing R] [Algebra ℤ R]
    (S : Submonoid ℤ) [IsLocalization S R] (f : A ⟶ B) :
    IsIso ((coefficientFunctor R).map f) ↔
      ∃ (n : S) (g : B ⟶ A), f ≫ g = mulBy A (n : ℤ) ∧ g ≫ f = mulBy B (n : ℤ) := by
  refine ⟨fun _ ↦ ?_, fun ⟨n, g, hA, hB⟩ ↦
    isIso_coefficientFunctor_map_of_isUnit_of_comp_eq_mulBy_of_comp_eq_mulBy R
      (by simpa only [eq_intCast] using IsLocalization.map_units R n)
      hA hB⟩
  let F : AbelianVariety K ⥤ WithCoefficients R K := coefficientFunctor R
  obtain ⟨n, g, hg⟩ := exists_zsmul_eq_coefficientFunctor_map R S (inv (F.map f))
  have hA : F.map (f ≫ g) = F.map (mulBy A (n : ℤ)) := by
    rw [F.map_comp, ← hg, Preadditive.comp_zsmul, IsIso.hom_inv_id, coefficientFunctor_map_mulBy]
  have hB : F.map (g ≫ f) = F.map (mulBy B (n : ℤ)) := by
    rw [F.map_comp, ← hg, Preadditive.zsmul_comp, IsIso.inv_hom_id, coefficientFunctor_map_mulBy]
  obtain ⟨dA, hdA⟩ := exists_zpow_eq_of_coefficientFunctor_map_eq R S hA
  obtain ⟨dB, hdB⟩ := exists_zpow_eq_of_coefficientFunctor_map_eq R S hB
  -- The product of the two exponents works for both compositions.
  let d := dA * dB
  refine ⟨n * d, g ^ (d : ℤ), ?_, ?_⟩
  · simp only [d, Submonoid.coe_mul]
    rw [Hom.comp_zpow, zpow_mul, hdA]
    simp only [mulBy_eq_zpow, ← zpow_mul, mul_assoc]
  · simp only [d, Submonoid.coe_mul]
    rw [Hom.zpow_comp, zpow_mul', hdB]
    simp only [mulBy_eq_zpow, ← zpow_mul, mul_assoc, mul_comm (dA : ℤ) (dB : ℤ)]

/-- An integral homomorphism becomes invertible with rational coefficients exactly when another
integral homomorphism composes with it on both sides to multiplication by the same nonzero
integer. -/
theorem isIso_rat_coefficientFunctor_map_iff (f : A ⟶ B) :
    IsIso ((coefficientFunctor ℚ).map f) ↔
      ∃ (n : ℤ) (g : B ⟶ A), n ≠ 0 ∧ f ≫ g = mulBy A n ∧ g ≫ f = mulBy B n := by
  rw [isIso_coefficientFunctor_map_iff_of_isLocalization ℚ ℤ⁰]
  exact ⟨fun ⟨n, g, hA, hB⟩ ↦ ⟨n, g, nonZeroDivisors.ne_zero n.property, hA, hB⟩,
    fun ⟨n, g, hn, hA, hB⟩ ↦ ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, g, hA, hB⟩⟩

/-- Over a localization `R` of `ℤ` at `S`, `B` is a retract of `A` with coefficients in `R`
exactly when there are integral homomorphisms `f : B ⟶ A` and `r : A ⟶ B` whose composite
`f ≫ r` is multiplication by an element of `S`. -/
theorem nonempty_retract_coefficientFunctor_iff_of_isLocalization (R : Type v) [CommRing R]
    [Algebra ℤ R] (S : Submonoid ℤ) [IsLocalization S R] (A B : AbelianVariety K) :
    Nonempty (Retract ((coefficientFunctor R).obj B) ((coefficientFunctor R).obj A)) ↔
      ∃ (n : S) (f : B ⟶ A) (r : A ⟶ B), f ≫ r = mulBy B (n : ℤ) := by
  let F : AbelianVariety K ⥤ WithCoefficients R K := coefficientFunctor R
  constructor
  · rintro ⟨ρ⟩
    -- Clear the denominators of the two coefficient homomorphisms separately.
    obtain ⟨m, f, hf⟩ := exists_zsmul_eq_coefficientFunctor_map R S ρ.i
    obtain ⟨k, r, hr⟩ := exists_zsmul_eq_coefficientFunctor_map R S ρ.r
    have hB : F.map (f ≫ r) = F.map (mulBy B ((m * k : S) : ℤ)) := by
      rw [F.map_comp, ← hf, ← hr, Preadditive.zsmul_comp, Preadditive.comp_zsmul, ρ.retract,
        smul_smul, coefficientFunctor_map_mulBy, Submonoid.coe_mul, mul_comm]
    -- The two integral composites agree up to torsion, which a further power removes.
    obtain ⟨d, hd⟩ := exists_zpow_eq_of_coefficientFunctor_map_eq R S hB
    refine ⟨m * k * d, f, r ^ (d : ℤ), ?_⟩
    rw [Hom.comp_zpow, hd]
    simp only [Submonoid.coe_mul, mulBy_eq_zpow, ← zpow_mul]
  · rintro ⟨n, f, r, h⟩
    exact nonempty_retract_coefficientFunctor_of_isUnit_of_comp_eq_mulBy R
      (by simpa only [eq_intCast] using IsLocalization.map_units R n) h

/-- With rational coefficients, `B` is a retract of `A` exactly when there are integral
homomorphisms `f : B ⟶ A` and `r : A ⟶ B` whose composite `f ≫ r` is multiplication by a
nonzero integer. -/
theorem nonempty_retract_rat_coefficientFunctor_iff (A B : AbelianVariety K) :
    Nonempty (Retract ((coefficientFunctor ℚ).obj B) ((coefficientFunctor ℚ).obj A)) ↔
      ∃ (n : ℤ) (f : B ⟶ A) (r : A ⟶ B), n ≠ 0 ∧ f ≫ r = mulBy B n := by
  rw [nonempty_retract_coefficientFunctor_iff_of_isLocalization ℚ ℤ⁰]
  exact ⟨fun ⟨n, f, r, h⟩ ↦ ⟨n, f, r, nonZeroDivisors.ne_zero n.property, h⟩,
    fun ⟨n, f, r, hn, h⟩ ↦ ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, f, r, h⟩⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
