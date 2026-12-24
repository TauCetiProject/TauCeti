/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Extension
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Extension

/-!
# The adele ring along a field extension

For an extension `L / K`, every infinite place `w` of `L` lies over its restriction
`w.comap (algebraMap K L)` to `K`, and Mathlib's `AbsoluteValue.Completion.map` is the
continuous extension `K_{w.comap (algebraMap K L)} → L_w` of `K → L`. Placewise, these maps
assemble into a ring homomorphism `K_∞ → L_∞` of infinite adele rings. Together with the finite
part `IsDedekindDomain.finiteAdeleExtension`, they give the extension map `𝔸_K → 𝔸_L` of adele
rings, which sends an adele `(a_v)_v` to `(a_{v(w)})_w`, where `v(w)` is the place of `K` below
`w`.

These are the maps along which the adeles and ideles of `K` and `L` are compared, for instance
under base change and norm.

## Main results

* `NumberField.infiniteAdeleExtension`, `NumberField.adeleExtension`: the extension maps of
  infinite adele rings and of adele rings.
* `NumberField.continuous_infiniteAdeleExtension`, `NumberField.continuous_adeleExtension`: they
  are continuous.
* `NumberField.infiniteAdeleExtension_algebraMap`, `NumberField.adeleExtension_algebraMap`: they
  extend `K → L` along the diagonal embeddings.
* `NumberField.eq_infiniteAdeleExtension_of_continuous`: for a number field `K`, the infinite
  extension map is the only continuous ring homomorphism with that property, because `K` is dense
  in `K_∞`.
* `NumberField.infiniteAdeleExtension_comp`, `NumberField.adeleExtension_comp`,
  `NumberField.infiniteAdeleExtension_self`, `NumberField.adeleExtension_self`: the tower
  composition and identity laws.
* `NumberField.adeleExtensionInfiniteComponent`, `NumberField.adeleExtensionFiniteComponent`: the
  components of the extension of an adele at the places of `L`, as ring homomorphisms into the
  completions; on `K` they are the algebra maps, and the finite components are integral at all but
  finitely many places.
* `NumberField.infiniteAdeleExtensionAlgebra`, `NumberField.adeleExtensionAlgebra`: the induced
  algebra structures, available in the corresponding scopes.
* `NumberField.zhatUnitsMap`: the units of the integral finite adeles `Ô_ℚ` of `ℚ` mapped to the
  units of the finite adeles of a number field; their images are integral
  (`NumberField.zhatUnitsMap_mem_integralAdeles`).
* `NumberField.finiteAdeleExtension_int_rat_injective`: the extension map of finite adeles from `ℚ`
  to a number field is injective.

## Provenance

These maps follow the FLT project's adele base-change construction
(`github.com/ImperialCollegeLondon/FLT`, `FLT/NumberField/InfiniteAdeleRing.lean` and
`FLT/NumberField/AdeleRing.lean`; Kevin Buzzard et al., Apache-2.0).
The finite component is described more specifically in `FiniteAdeleRing/Extension.lean`.
-/

public section

open IsDedekindDomain

namespace NumberField

section Infinite

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The extension map of infinite adele rings along `L / K`: the component at an infinite place `w`
of `L` is the image of the component at `w.comap (algebraMap K L)` under the completion map
`K_{w.comap (algebraMap K L)} → L_w`. -/
noncomputable def infiniteAdeleExtension : InfiniteAdeleRing K →+* InfiniteAdeleRing L :=
  RingHom.pi fun w ↦
    (AbsoluteValue.Completion.map _ w.val).comp (Pi.evalRingHom _ (w.comap (algebraMap K L)))

variable {K L} in
/-- The component of `infiniteAdeleExtension K L x` at `w` is the image of the component of `x` at
`w.comap (algebraMap K L)`. -/
@[simp]
theorem infiniteAdeleExtension_apply (x : InfiniteAdeleRing K) (w : InfinitePlace L) :
    infiniteAdeleExtension K L x w =
      AbsoluteValue.Completion.map _ w.val (x (w.comap (algebraMap K L))) :=
  (rfl)

/-- The extension map of infinite adele rings is continuous. -/
@[continuity, fun_prop]
theorem continuous_infiniteAdeleExtension : Continuous (infiniteAdeleExtension K L) :=
  continuous_pi fun w ↦ (AbsoluteValue.Completion.continuous_map _ w.val).comp (continuous_apply _)

/-- The extension map of infinite adele rings extends `K → L` along the diagonal embeddings. -/
@[simp]
theorem infiniteAdeleExtension_algebraMap (x : K) :
    infiniteAdeleExtension K L (algebraMap K (InfiniteAdeleRing K) x) =
      algebraMap L (InfiniteAdeleRing L) (algebraMap K L x) := by
  funext w
  rw [infiniteAdeleExtension_apply, InfiniteAdeleRing.algebraMap_apply,
    InfiniteAdeleRing.algebraMap_apply, AbsoluteValue.Completion.map_coe]
  -- `WithAbs.map_apply` identifies the underlying type synonyms on the two sides.
  simp only [WithAbs.map_apply]

/-- For a number field `K`, `infiniteAdeleExtension` is the only continuous ring homomorphism of
infinite adele rings extending `K → L` along the diagonal embeddings: `K` is dense in `K_∞`, and
`L_∞` is Hausdorff. -/
theorem eq_infiniteAdeleExtension_of_continuous [NumberField K]
    {f : InfiniteAdeleRing K →+* InfiniteAdeleRing L} (hf : Continuous f)
    (hfK : ∀ x : K, f (algebraMap K _ x) = algebraMap L _ (algebraMap K L x)) :
    f = infiniteAdeleExtension K L :=
  DFunLike.coe_injective <| (InfiniteAdeleRing.denseRange_algebraMap K).equalizer hf
    (continuous_infiniteAdeleExtension K L) (funext fun x ↦ by simp [hfK])

/-- The extension maps of infinite adele rings compose in a tower `K ⊆ L ⊆ M`. -/
@[simp]
theorem infiniteAdeleExtension_comp (M : Type*) [Field M] [Algebra L M]
    [Algebra K M] [IsScalarTower K L M] :
    (infiniteAdeleExtension L M).comp (infiniteAdeleExtension K L) =
      infiniteAdeleExtension K M := by
  ext x
  funext w
  simp only [RingHom.comp_apply, infiniteAdeleExtension_apply]
  let v := (w.comap (algebraMap L M)).comap (algebraMap K L)
  have hv : v = w.comap (algebraMap K M) := by
    dsimp [v]
    rw [← InfinitePlace.comap_comp, ← IsScalarTower.algebraMap_eq K L M]
  let hwo : w.LiesOver v := hv.symm ▸ inferInstance
  have h :
      (AbsoluteValue.Completion.map (w.comap (algebraMap L M)).val w.val).comp
        (AbsoluteValue.Completion.map v.val (w.comap (algebraMap L M)).val) =
        @AbsoluteValue.Completion.map K M _ _ _ v.val w.val hwo := by
    exact AbsoluteValue.Completion.map_comp_map v.val (w.comap (algebraMap L M)).val w.val
  calc
    _ = (@AbsoluteValue.Completion.map K M _ _ _ v.val w.val hwo) (x v) :=
      RingHom.congr_fun h (x v)
    _ = _ := by
      have htransport (p q : InfinitePlace K) (hp : w.LiesOver p) (hq : w.LiesOver q)
          (heq : p = q) :
          (@AbsoluteValue.Completion.map K M _ _ _ p.val w.val hp) (x p) =
            (@AbsoluteValue.Completion.map K M _ _ _ q.val w.val hq) (x q) := by
        cases heq
        rfl
      exact htransport v (w.comap (algebraMap K M)) hwo inferInstance hv

/-- Extension of infinite adeles along the identity extension is the identity map. -/
@[simp]
theorem infiniteAdeleExtension_self :
    infiniteAdeleExtension K K = RingHom.id (InfiniteAdeleRing K) := by
  ext x
  funext w
  simp only [infiniteAdeleExtension_apply, RingHom.id_apply, Algebra.algebraMap_self,
    InfinitePlace.comap_id]
  have hwo : w.LiesOver w := ⟨rfl⟩
  have h : AbsoluteValue.Completion.map w.val w.val = RingHom.id _ := by
    apply DFunLike.coe_injective
    apply (AbsoluteValue.Completion.denseRange_coe w.val).equalizer
      (AbsoluteValue.Completion.continuous_map w.val w.val) continuous_id
    funext y
    simp [Function.comp_apply, AbsoluteValue.Completion.map_coe]
  exact RingHom.congr_fun h (x w)

/-- The algebra structure on infinite adeles induced by `infiniteAdeleExtension`, available in
the `InfiniteAdeleExtension` scope. -/
@[reducible]
noncomputable def infiniteAdeleExtensionAlgebra :
    Algebra (InfiniteAdeleRing K) (InfiniteAdeleRing L) :=
  (infiniteAdeleExtension K L).toAlgebra

scoped[InfiniteAdeleExtension] attribute [instance]
  NumberField.infiniteAdeleExtensionAlgebra

open scoped InfiniteAdeleExtension

/-- The algebra map of `infiniteAdeleExtensionAlgebra` is the infinite extension map. -/
@[simp]
theorem algebraMap_infiniteAdeleExtensionAlgebra :
    algebraMap (InfiniteAdeleRing K) (InfiniteAdeleRing L) =
      infiniteAdeleExtension K L :=
  RingHom.algebraMap_toAlgebra _

end Infinite

section IntegralUnits

open IsDedekindDomain.FiniteAdeleRing

variable (E : Type*) [Field E] [NumberField E]

/-- The units of the integral finite adeles `Ô_ℚ` of `ℚ`, mapped to the units of the finite adeles
of a number field `E` along `ℚ ⊆ E` by `finiteAdeleExtension`. -/
noncomputable def zhatUnitsMap : (integralAdeles ℤ ℚ)ˣ →* (FiniteAdeleRing (𝓞 E) E)ˣ :=
  Units.map ((finiteAdeleExtension ℤ ℚ (𝓞 E) E).comp (integralAdeles ℤ ℚ).val.toRingHom)

variable {E} in
@[simp]
theorem coe_zhatUnitsMap (ε : (integralAdeles ℤ ℚ)ˣ) :
    (zhatUnitsMap E ε : FiniteAdeleRing (𝓞 E) E) =
      finiteAdeleExtension ℤ ℚ (𝓞 E) E (ε : integralAdeles ℤ ℚ) :=
  (rfl)

variable {E} in
/-- Units of the integral finite adeles `Ô_ℚ` of `ℚ`, read in `𝔸ᶠ[E]`, are integral. -/
theorem zhatUnitsMap_mem_integralAdeles (ε : (integralAdeles ℤ ℚ)ˣ) :
    (zhatUnitsMap E ε : FiniteAdeleRing (𝓞 E) E) ∈ integralAdeles (𝓞 E) E := by
  rw [coe_zhatUnitsMap, mem_integralAdeles]
  intro w
  rw [finiteAdeleExtension_apply]
  exact HeightOneSpectrum.adicCompletionExtension_mem_adicCompletionIntegers ℚ E _ w
    ⟨_, mem_integralAdeles.1 (ε : integralAdeles ℤ ℚ).property (w.under ℤ)⟩

/-- The extension map of finite adeles from `ℚ` to a number field `E` is injective. -/
theorem finiteAdeleExtension_int_rat_injective :
    Function.Injective (finiteAdeleExtension ℤ ℚ (𝓞 E) E) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦
    eq_zero_of_forall_algebraMap_mul_mem_integralAdeles fun x ↦ ?_
  rw [← finiteAdeleExtension_mem_integralAdeles_iff (B := 𝓞 E) (L := E), map_mul, ha, mul_zero]
  exact zero_mem _

end IntegralUnits

section Adele

variable (R K B L : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing B] [IsDedekindDomain B] [Algebra R B] [Algebra.IsIntegral R B]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [Algebra B L] [IsFractionRing B L]
  [IsScalarTower R B L]

/-- The extension map of adele rings along an integral extension `B / R` of Dedekind domains with
fraction fields `L / K`: `infiniteAdeleExtension` on the infinite component and
`finiteAdeleExtension` on the finite component. -/
noncomputable def adeleExtension : AdeleRing R K →+* AdeleRing B L :=
  (infiniteAdeleExtension K L).prodMap (finiteAdeleExtension R K B L)

variable {R K B L} in
/-- The infinite component of `adeleExtension R K B L a` is the infinite extension of the infinite
component of `a`. -/
@[simp]
theorem adeleExtension_fst (a : AdeleRing R K) :
    (adeleExtension R K B L a).1 = infiniteAdeleExtension K L a.1 :=
  (rfl)

variable {R K B L} in
/-- The finite component of `adeleExtension R K B L a` is the finite extension of the finite
component of `a`. -/
@[simp]
theorem adeleExtension_snd (a : AdeleRing R K) :
    (adeleExtension R K B L a).2 = finiteAdeleExtension R K B L a.2 :=
  (rfl)

/-- The extension map of adele rings is continuous. -/
@[continuity, fun_prop]
theorem continuous_adeleExtension : Continuous (adeleExtension R K B L) :=
  (continuous_infiniteAdeleExtension K L).prodMap
    (continuous_finiteAdeleExtension R K B L)

/-- The extension map of adele rings extends `K → L` along the diagonal embeddings. -/
@[simp]
theorem adeleExtension_algebraMap (x : K) :
    adeleExtension R K B L (algebraMap K (AdeleRing R K) x) =
      algebraMap L (AdeleRing B L) (algebraMap K L x) := by
  refine Prod.ext ?_ ?_
  · rw [adeleExtension_fst, AdeleRing.algebraMap_fst_def, AdeleRing.algebraMap_fst_def]
    exact infiniteAdeleExtension_algebraMap K L x
  · rw [adeleExtension_snd, AdeleRing.algebraMap_snd_def, AdeleRing.algebraMap_snd_def]
    exact finiteAdeleExtension_algebraMap R K B L x

/-- The extension maps of adele rings compose in a tower `K ⊆ L ⊆ M`. -/
@[simp]
theorem adeleExtension_comp (C M : Type*) [CommRing C] [IsDedekindDomain C]
    [Algebra B C] [Algebra.IsIntegral B C] [Field M] [Algebra L M] [Algebra B M]
    [IsScalarTower B L M] [Algebra C M] [IsFractionRing C M] [IsScalarTower B C M] [Algebra R C]
    [Algebra.IsIntegral R C] [Algebra K M] [Algebra R M] [IsScalarTower R K M]
    [IsScalarTower R C M] [IsScalarTower K L M] :
    (adeleExtension B L C M).comp (adeleExtension R K B L) = adeleExtension R K C M := by
  ext a : 1
  refine Prod.ext ?_ ?_
  · simp only [RingHom.comp_apply, adeleExtension_fst]
    exact RingHom.congr_fun (infiniteAdeleExtension_comp K L M) a.1
  · simp only [RingHom.comp_apply, adeleExtension_snd]
    exact RingHom.congr_fun (finiteAdeleExtension_comp R K B L C M) a.2

/-- Extension of adeles along the identity extension is the identity map. -/
@[simp]
theorem adeleExtension_self : adeleExtension R K R K = RingHom.id (AdeleRing R K) := by
  ext a : 1
  refine Prod.ext ?_ ?_
  · simpa only [adeleExtension_fst, RingHom.id_apply] using
      RingHom.congr_fun (infiniteAdeleExtension_self K) a.1
  · simpa only [adeleExtension_snd, RingHom.id_apply] using
      RingHom.congr_fun (finiteAdeleExtension_self R K) a.2

/-- The component at an infinite place `w` of `L` of the extension to `L` of an adele of `K`. -/
noncomputable def adeleExtensionInfiniteComponent (w : InfinitePlace L) :
    AdeleRing R K →+* w.Completion :=
  (Pi.evalRingHom _ w).comp ((RingHom.fst _ _).comp (adeleExtension R K B L))

/-- The component at a finite place `v` of `L` of the extension to `L` of an adele of `K`. -/
noncomputable def adeleExtensionFiniteComponent (v : HeightOneSpectrum B) :
    AdeleRing R K →+* v.adicCompletion L :=
  (RestrictedProduct.evalRingHom _ v).comp ((RingHom.snd _ _).comp (adeleExtension R K B L))

/-- The infinite component of the extension of an adele is its `w`-coordinate. -/
@[simp]
theorem adeleExtensionInfiniteComponent_apply (w : InfinitePlace L) (a : AdeleRing R K) :
    adeleExtensionInfiniteComponent R K B L w a = (adeleExtension R K B L a).1 w :=
  (rfl)

/-- The finite component of the extension of an adele is its `v`-coordinate. -/
@[simp]
theorem adeleExtensionFiniteComponent_apply (v : HeightOneSpectrum B) (a : AdeleRing R K) :
    adeleExtensionFiniteComponent R K B L v a = (adeleExtension R K B L a).2 v :=
  (rfl)

/-- The infinite components of the extension of a principal adele `c ∈ K` are the images of `c` in
the completions of `L`. -/
theorem adeleExtensionInfiniteComponent_algebraMap (w : InfinitePlace L) (c : K) :
    adeleExtensionInfiniteComponent R K B L w (algebraMap K (AdeleRing R K) c) =
      algebraMap L w.Completion (algebraMap K L c) := by
  rw [adeleExtensionInfiniteComponent_apply, adeleExtension_algebraMap,
    AdeleRing.algebraMap_fst_apply, InfinitePlace.Completion.algebraMap_apply_eq_coe]

/-- The finite components of the extension of a principal adele `c ∈ K` are the images of `c` in
the completions of `L`. -/
theorem adeleExtensionFiniteComponent_algebraMap (v : HeightOneSpectrum B) (c : K) :
    adeleExtensionFiniteComponent R K B L v (algebraMap K (AdeleRing R K) c) =
      algebraMap L (v.adicCompletion L) (algebraMap K L c) := by
  rw [adeleExtensionFiniteComponent_apply, adeleExtension_algebraMap,
    AdeleRing.algebraMap_snd_apply, HeightOneSpectrum.algebraMap_adicCompletion,
    Function.comp_apply, Algebra.algebraMap_self_apply]

/-- The finite components of the extension of an adele are integral at all but finitely many
finite places of `L`. -/
theorem eventually_adeleExtensionFiniteComponent_mem_adicCompletionIntegers (a : AdeleRing R K) :
    ∀ᶠ v : HeightOneSpectrum B in Filter.cofinite,
      adeleExtensionFiniteComponent R K B L v a ∈ v.adicCompletionIntegers L :=
  (adeleExtension R K B L a).2.property

/-- The algebra structure on adeles induced by `adeleExtension`, available in the
`AdeleExtension` scope. -/
@[reducible]
noncomputable def adeleExtensionAlgebra : Algebra (AdeleRing R K) (AdeleRing B L) :=
  (adeleExtension R K B L).toAlgebra

scoped[AdeleExtension] attribute [instance] NumberField.adeleExtensionAlgebra

open scoped AdeleExtension

/-- The algebra map of `adeleExtensionAlgebra` is the adele extension map. -/
@[simp]
theorem algebraMap_adeleExtensionAlgebra :
    algebraMap (AdeleRing R K) (AdeleRing B L) = adeleExtension R K B L :=
  RingHom.algebraMap_toAlgebra _

end Adele

end NumberField
