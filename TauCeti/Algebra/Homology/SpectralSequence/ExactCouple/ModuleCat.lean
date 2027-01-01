/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Homology.SpectralSequence.ExactCouple.Hom
public import TauCeti.Algebra.Homology.SpectralSequence.ExactCouple.Power

/-!
# Elements of derived exact couples of modules

For an exact couple of modules, `TauCeti.ExactCouple.derivedClass` sends a cycle of the differential
`d = j ∘ k` to its class in the derived couple. Every element of the derived `E` term arises this
way, two cycles have the same class exactly when they differ by a boundary, and the maps of the
derived couple and its morphisms act on these classes through the original maps.

## Main declarations

* `TauCeti.ExactCouple.derivedClass`: the class of a cycle in the derived couple.
* `TauCeti.ExactCouple.derivedClass_eq_iff`: when two cycles have the same class.
* `TauCeti.ExactCouple.derivedEMap_derivedClass`: morphisms preserve classes of cycles.
-/

public noncomputable section

namespace TauCeti

open CategoryTheory Category Limits

universe u v

variable {R : Type u} [CommRing R] {κ : Type*} [AddCommGroup κ] {a b c : κ}

namespace ExactCouple

section Elements

variable (X : ExactCouple (ModuleCat.{v} R) a b c)

/-- The inclusion of the `D` term of the derived couple is injective. -/
lemma derivedDι_injective (y : κ) : Function.Injective (X.derivedDι y).hom :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- The corestriction of `i` to the `D` term of the derived couple is surjective. -/
lemma toDerivedD_surjective {x y : κ} (h : x + a = y) :
    Function.Surjective (X.toDerivedD h).hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

/-! ### Classes of cycles in the derived couple -/

/-- The class in the derived couple of a cycle of the differential `d = j ∘ k`. -/
def derivedClass (p : κ) :
    LinearMap.ker (X.shortComplex p).g.hom →ₗ[R] X.derivedE p :=
  (X.shortComplex p).moduleCatHomologyClass

/-- The class in the derived couple is the homology class in the short complex of differentials. -/
lemma derivedClass_apply (p : κ) (z : LinearMap.ker (X.shortComplex p).g.hom) :
    X.derivedClass p z = (X.shortComplex p).moduleCatHomologyClass z :=
  (rfl)

/-- The class of a cycle is the projection to homology of the corresponding categorical cycle. -/
lemma derivedClass_eq_homologyπ (p : κ) (z : LinearMap.ker (X.shortComplex p).g.hom) :
    X.derivedClass p z =
      (X.shortComplex p).homologyπ.hom ((X.shortComplex p).moduleCatCyclesIso.inv.hom z) := by
  rw [derivedClass_apply, ShortComplex.moduleCatHomologyClass_eq_homologyπ]

lemma derivedClass_eq_iff (p : κ) (z z' : LinearMap.ker (X.shortComplex p).g.hom) :
    X.derivedClass p z = X.derivedClass p z' ↔
      ∃ w : X.E (p - (c + b)),
        (X.d (show p - (c + b) + c + b = p by abel)).hom w = (z : X.E p) - z' := by
  rw [derivedClass_apply, derivedClass_apply, ShortComplex.moduleCatHomologyClass_apply,
    ShortComplex.moduleCatHomologyClass_apply]
  have hinj : Function.Injective (X.shortComplex p).moduleCatHomologyIso.inv.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  exact hinj.eq_iff.trans
    ((X.shortComplex p).moduleCatLeftHomologyData_π_hom_eq_iff z z')

/-- Every element of the `E` term of the derived couple is the class of a cycle. -/
lemma derivedClass_surjective (p : κ) : Function.Surjective (X.derivedClass p) := by
  intro y
  obtain ⟨z, hz⟩ := (X.shortComplex p).moduleCatLeftHomologyData_π_hom_surjective
    ((X.shortComplex p).moduleCatHomologyIso.hom.hom y)
  refine ⟨z, ?_⟩
  rw [derivedClass_apply, ShortComplex.moduleCatHomologyClass_apply, hz]
  exact (X.shortComplex p).moduleCatHomologyIso.hom_inv_id_apply y

/-- The map `k` of the derived couple sends the class of a cycle `z` to `k z`. -/
@[simp]
lemma derivedDι_derivedK_derivedClass {p q : κ} (h : p + c = q)
    (z : LinearMap.ker (X.shortComplex p).g.hom) :
    (X.derivedDι q).hom ((X.derivedK h).hom (X.derivedClass p z)) = (X.k h).hom z := by
  have e₁ : (X.derivedDι q).hom ((X.derivedK h).hom ((X.shortComplex p).homologyπ.hom
      ((X.shortComplex p).moduleCatCyclesIso.inv.hom z))) =
      (X.k h).hom ((X.shortComplex p).iCycles.hom
        ((X.shortComplex p).moduleCatCyclesIso.inv.hom z)) :=
    ConcreteCategory.congr_hom (X.homologyπ_derivedK_ι h) _
  have e₂ : (X.k h).hom ((X.shortComplex p).iCycles.hom
      ((X.shortComplex p).moduleCatCyclesIso.inv.hom z)) = (X.k h).hom z :=
    congrArg (X.k h).hom ((X.shortComplex p).moduleCatCyclesIso_inv_iCycles_apply z)
  rw [derivedClass_eq_homologyπ, ← e₂, ← e₁]

/-- The image of `j` consists of cycles of the differential `d = j ∘ k`. -/
lemma j_apply_mem_ker {w y : κ} (h : w + b = y) (v : X.D w) :
    (X.j h).hom v ∈ LinearMap.ker (X.shortComplex y).g.hom :=
  ConcreteCategory.congr_hom (X.j_comp_shortComplex_g h) v


/-- The map `j` of the derived couple sends `i u` to the class of `j u`. -/
lemma derivedJ_toDerivedD {b' : κ} (hb : b' + a = b) {w x y : κ}
    (hwx : w + a = x) (h : x + b' = y) (hwy : w + b = y) (v : X.D w) :
    (X.derivedJ hb h).hom ((X.toDerivedD hwx).hom v) =
      X.derivedClass y ⟨(X.j hwy).hom v, X.j_apply_mem_ker hwy v⟩ := by
  rw [derivedClass_apply]
  refine (ConcreteCategory.congr_hom (X.toDerivedD_comp_derivedJ hb hwx h hwy) v).trans ?_
  apply ShortComplex.homologyπ_eq_moduleCatHomologyClass
  exact ConcreteCategory.congr_hom ((X.shortComplex y).liftCycles_i _ _) v

end Elements

/-- The differential `d = j ∘ k` applied to an element. -/
lemma d_apply_eq (Y : ExactCouple (ModuleCat.{v} R) a b c) {x y : κ}
    (h : x + c + b = y) (w : Y.E x) :
    (Y.d h).hom w = (Y.j h).hom ((Y.k (rfl : x + c = x + c)).hom w) :=
  ConcreteCategory.congr_hom (Y.d_eq h (rfl : x + c = x + c) h) w

/-- The class in the derived couple of a boundary is zero. -/
lemma derivedClass_eq_zero_of_d (Y : ExactCouple (ModuleCat.{v} R) a b c)
    {p₀ p : κ} (hp : p₀ + c + b = p) (w : Y.E p₀) (z : LinearMap.ker (Y.shortComplex p).g.hom)
    (hz : (z : Y.E p) = (Y.d hp).hom w) : Y.derivedClass p z = 0 := by
  obtain rfl : p₀ = p - (c + b) := by rw [← hp]; abel
  rw [← map_zero (Y.derivedClass p), Y.derivedClass_eq_iff]
  refine ⟨w, ?_⟩
  simpa using hz.symm

/-- A power of `i` on the derived couple, applied to the image of `v` under `i`,
is the next power of `i` applied to `v`. -/
lemma derived_pow_toDerivedD (Y : ExactCouple (ModuleCat.{v} R) a b c)
    (b' : κ) (hb : b' + a = b) (m : ℕ) {w x y : κ}
    (hwx : w + a = x) (hxy : x + m • a = y) (hwy : w + (m + 1) • a = y) (v : Y.D w) :
    (Y.derivedDι y).hom
      (((Y.derived b' hb).iPow m hxy).hom ((Y.toDerivedD hwx).hom v)) =
        (Y.iPow (m + 1) hwy).hom v := by
  have e₁ : (Y.derivedDι y).hom
      (((Y.derived b' hb).iPow m hxy).hom ((Y.toDerivedD hwx).hom v)) =
      (Y.iPow m hxy).hom ((Y.derivedDι x).hom ((Y.toDerivedD hwx).hom v)) := by
    exact Y.derived_iPow_comp_derivedDι_apply b' hb m hxy _
  have e₂ : (Y.derivedDι x).hom ((Y.toDerivedD hwx).hom v) = (Y.i hwx).hom v :=
    ConcreteCategory.congr_hom (Y.toDerivedD_ι hwx) v
  have e₃ : (Y.iPow (m + 1) hwy).hom v = (Y.iPow m hxy).hom ((Y.i hwx).hom v) := by
    exact Y.iPow_succ'_apply m hwy hwx hxy v
  rw [e₁, e₂, e₃]

/-- An element whose image under `k` lies in the image of a positive power of `i` is a cycle. -/
lemma mem_ker_of_k_eq (Y : ExactCouple (ModuleCat.{v} R) a b c)
    (m : ℕ) {p p₁ : κ} (hp₁ : p₁ + (m + 1) • a = p + c)
    (x : Y.E p) (u : Y.D p₁)
    (hx : (Y.k (rfl : p + c = p + c)).hom x = (Y.iPow (m + 1) hp₁).hom u) :
    x ∈ LinearMap.ker (Y.shortComplex p).g.hom := by
  rw [LinearMap.mem_ker, d_apply_eq, hx]
  exact Y.iPow_succ_comp_j_apply m hp₁ _ u

/-- The class of a cycle `z₁ + s • z₂` is the corresponding linear combination of classes. -/
lemma derivedClass_add_zsmul (Y : ExactCouple (ModuleCat.{v} R) a b c) (p : κ)
    (s : ℤ) (z z₁ z₂ : LinearMap.ker (Y.shortComplex p).g.hom)
    (h : (z : Y.E p) = (z₁ : Y.E p) + s • (z₂ : Y.E p)) :
    Y.derivedClass p z = Y.derivedClass p z₁ + s • Y.derivedClass p z₂ := by
  have e : z = z₁ + s • z₂ := Subtype.ext h
  rw [e, map_add, map_zsmul]

/-- If `k x = i ^ (m + 1) u`, then `k` of the derived couple sends the class of `x`
to `i ^ m` applied to the image of `u`. -/
lemma derived_k_eq_of_k_eq (Y : ExactCouple (ModuleCat.{v} R) a b c)
    (b' : κ) (hb : b' + a = b) (m : ℕ) {p p₁ : κ}
    (hp₁ : p₁ + (m + 1) • a = p + c) (e : p₁ + a + m • a = p + c)
    (x : LinearMap.ker (Y.shortComplex p).g.hom) (u : Y.D p₁)
    (hx : (Y.k (rfl : p + c = p + c)).hom x = (Y.iPow (m + 1) hp₁).hom u) :
    ((Y.derived b' hb).k (rfl : p + c = p + c)).hom (Y.derivedClass p x) =
      ((Y.derived b' hb).iPow m e).hom ((Y.toDerivedD (rfl : p₁ + a = p₁ + a)).hom u) := by
  apply Y.derivedDι_injective (p + c)
  -- The rewriting uses `(Y.derived b' hb).D = Y.derivedD` and
  -- `(Y.derived b' hb).E = Y.derivedE`.
  erw [derived_k, Y.derivedDι_derivedK_derivedClass,
    derived_pow_toDerivedD Y b' hb m rfl e hp₁]
  exact hx

/-- If `j w` differs from a cycle by a boundary, correcting `w` by the image under `k` gives the
desired value of `j` without changing a positive power of `i` applied to `w`. -/
lemma exists_sub_k_of_derivedClass_eq (Y : ExactCouple (ModuleCat.{v} R) a b c)
    (m : ℕ) {t t₁ t₂ : κ} (ht₁ : t₁ + (m + 1) • a = t + c) (ht₂ : t₁ + b = t₂)
    (w : Y.D t₁) (z₀ : LinearMap.ker (Y.shortComplex t₂).g.hom)
    (h : Y.derivedClass t₂ ⟨(Y.j ht₂).hom w, Y.j_apply_mem_ker ht₂ w⟩ = Y.derivedClass t₂ z₀) :
    ∃ w' : Y.D t₁, (Y.iPow (m + 1) ht₁).hom w' = (Y.iPow (m + 1) ht₁).hom w ∧
      (Y.j ht₂).hom w' = (z₀ : Y.E t₂) := by
  obtain ⟨z, hz⟩ := (Y.derivedClass_eq_iff t₂ _ _).1 h
  have kz : t₂ - (c + b) + c = t₁ := by rw [← ht₂]; abel
  refine ⟨w - (Y.k kz).hom z, ?_, ?_⟩
  · have hk : (Y.iPow (m + 1) ht₁).hom ((Y.k kz).hom z) = 0 := by
      exact Y.k_comp_iPow_succ_apply m kz ht₁ z
    rw [map_sub, hk, sub_zero]
  · rw [map_sub]
    have hdk :
        (Y.d (show t₂ - (c + b) + c + b = t₂ by abel)).hom z =
          (Y.j ht₂).hom ((Y.k kz).hom z) :=
      ConcreteCategory.congr_hom (Y.d_eq (by abel) kz ht₂) z
    rw [hdk.symm.trans hz]
    exact sub_sub_cancel _ _

/-! ### Naturality -/

section MapClass

variable {X Y : ExactCouple (ModuleCat.{v} R) a b c}

/-- A morphism of exact couples maps cycles to cycles. -/
lemma homE_mem_ker_d (f : X ⟶ Y) {p : κ} {x : X.E p}
    (hx : x ∈ LinearMap.ker (X.shortComplex p).g.hom) :
    (Hom.homE f p).hom x ∈ LinearMap.ker (Y.shortComplex p).g.hom := by
  have hx' : (X.d (add_assoc p c b)).hom x = 0 := hx
  have e : (Y.d (add_assoc p c b)).hom ((Hom.homE f p).hom x) =
      (Hom.homE f _).hom ((X.d (add_assoc p c b)).hom x) :=
    ConcreteCategory.congr_hom (f.comm_d (add_assoc p c b)) x
  rw [hx', map_zero] at e
  exact e

/-- A morphism of exact couples sends the class of a cycle to the class of its image. -/
@[simp]
lemma derivedEMap_derivedClass (f : X ⟶ Y) (p : κ)
    (x : LinearMap.ker (X.shortComplex p).g.hom) :
    (derivedEMap f p).hom (X.derivedClass p x) =
      Y.derivedClass p ⟨(Hom.homE f p).hom x, homE_mem_ker_d f x.property⟩ := by
  have e₁ : (derivedEMap f p).hom ((X.shortComplex p).homologyπ.hom
      ((X.shortComplex p).moduleCatCyclesIso.inv.hom x)) =
      (Y.shortComplex p).homologyπ.hom ((ShortComplex.cyclesMap (shortComplexMap f p)).hom
        ((X.shortComplex p).moduleCatCyclesIso.inv.hom x)) :=
    ConcreteCategory.congr_hom (homologyπ_derivedEMap f p) _
  rw [derivedClass_eq_homologyπ X p x, e₁, derivedClass_apply Y]
  apply ShortComplex.homologyπ_eq_moduleCatHomologyClass
  have e₃ : (Y.shortComplex p).iCycles.hom ((ShortComplex.cyclesMap (shortComplexMap f p)).hom
      ((X.shortComplex p).moduleCatCyclesIso.inv.hom x)) =
      (shortComplexMap f p).τ₂.hom ((X.shortComplex p).iCycles.hom
        ((X.shortComplex p).moduleCatCyclesIso.inv.hom x)) :=
    ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i (shortComplexMap f p)) _
  rw [e₃, shortComplexMap_τ₂]
  exact congrArg (Hom.homE f p).hom
    ((X.shortComplex p).moduleCatCyclesIso_inv_iCycles_apply x)

end MapClass

end ExactCouple
end TauCeti
