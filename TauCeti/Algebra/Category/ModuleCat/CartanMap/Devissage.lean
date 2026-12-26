/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Quotient
public import TauCeti.Algebra.Category.FGModuleCat.Zero
public import TauCeti.Algebra.Category.ModuleCat.Annihilated
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.RestrictScalars
public import TauCeti.CategoryTheory.Abelian.SerreClass.FiniteFlag
public import TauCeti.CategoryTheory.GrothendieckGroup.Devissage
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.CategoryTheory.ObjectProperty.Small

/-!
# Dévissage for finitely generated modules

Let `f : R →+* S` be a surjective ring homomorphism with kernel `I`, and let `R` be noetherian.
Restriction of scalars identifies the finitely generated `S`-modules with the finitely generated
`R`-modules annihilated by `I`. If a power `Iⁿ` kills a finitely generated `R`-module `M`, then the
factors of the filtration `M ⊇ I M ⊇ I² M ⊇ ⋯ ⊇ Iⁿ M = 0` are annihilated by `I`. The dévissage
theorem of `TauCeti.CategoryTheory.GrothendieckGroup.Devissage` therefore gives two isomorphisms.

* If `I` is nilpotent, then `G₀(mod S) ≃+ G₀(mod R)`. For example, `G₀` of a noetherian ring does
  not change on passing to the quotient by a nilpotent two-sided ideal.
* In general `G₀(mod S)` is the `K₀` of the category of finitely generated `R`-modules killed by
  some power of `I`. For commutative `R` these are the finitely generated modules supported on the
  closed subset `V(I)`.

No commutativity is assumed, and the modules annihilated by `I` need not be closed under extensions.

## Main definitions

* `FGModuleCat.isPowTorsion`: the finitely generated modules killed by a power of an ideal. Over a
  noetherian ring they form a Serre class if the ideal is two-sided.
* `TauCeti.finiteModulesK0EquivAbelianK0`: over a noetherian ring, `G₀(mod R)` is the `K₀` of the
  abelian category of finitely generated modules.
* `RingHom.finiteModulesK0DevissageEquiv`: the isomorphism `G₀(mod S) ≃+ G₀(mod R)` for a nilpotent
  kernel.
* `RingHom.finiteModulesK0PowTorsionEquiv`: the isomorphism from `G₀(mod S)` to the `K₀` of the
  finitely generated modules killed by a power of the kernel.

## Main results

* `RingHom.essImage_finiteModulesRestrictScalars_iff`: the finitely generated `R`-modules that come
  from `S` are those annihilated by the kernel.
* `RingHom.hasFiniteFlag_essImage_finiteModulesRestrictScalars_iff`: the finitely generated
  `R`-modules with a finite filtration with factors from `S` are those killed by a power of the
  kernel.
* `RingHom.finiteModulesK0Restrict_bijective`: restriction of scalars on `G₀` is bijective when the
  kernel is nilpotent.

## References

* D. Quillen, *Higher algebraic K-theory: I*, §5, Theorem 4 and its corollaries.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, §6.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.ExactStructure

universe u v

namespace FGModuleCat

/-- The finitely generated `R`-modules killed by some power of an ideal `I`. -/
def isPowTorsion {R : Type u} [Ring R] (I : Ideal R) : ObjectProperty (FGModuleCat.{v} R) :=
  fun M ↦ ∃ n : ℕ, I ^ n • (⊤ : Submodule R M) = ⊥

theorem isPowTorsion_iff {R : Type u} [Ring R] (I : Ideal R) (M : FGModuleCat.{v} R) :
    isPowTorsion I M ↔ ∃ n : ℕ, I ^ n • (⊤ : Submodule R M) = ⊥ :=
  Iff.rfl

/-- If `I` is nilpotent, then every finitely generated module is killed by a power of `I`. -/
theorem isPowTorsion_of_isNilpotent {R : Type u} [Ring R] {I : Ideal R} (hI : IsNilpotent I)
    (M : FGModuleCat.{v} R) : isPowTorsion I M :=
  hI.imp fun n hn ↦ by rw [hn, Submodule.zero_eq_bot, Submodule.bot_smul]

end FGModuleCat

namespace TauCeti

/-- Over a noetherian ring, the exact `K₀` of the finitely generated modules is the `K₀` of the
abelian category of finitely generated modules. -/
noncomputable def finiteModulesK0EquivAbelianK0 (R : Type u) [Ring R] [IsNoetherianRing R] :
    ExactK0.{u} (finiteModulesExactStructure R) ≃+ AbelianK0.{u} (FGModuleCat.{u} R) :=
  (ExactK0.ofLEEquiv fun S ↦ by rw [finiteModulesExactStructure_eq_abelian]).trans
    (AbelianK0.toExactK0 _).symm

@[simp]
theorem finiteModulesK0EquivAbelianK0_of (R : Type u) [Ring R] [IsNoetherianRing R]
    (M : FGModuleCat.{u} R) :
    finiteModulesK0EquivAbelianK0 R (ExactK0.of M) = AbelianK0.of M := by
  simp [finiteModulesK0EquivAbelianK0]

end TauCeti

namespace RingHom

variable {R S : Type u} [Ring R] [Ring S] (f : R →+* S)
  (hf : letI := f.toModule; Module.Finite R S)

instance : (f.finiteModulesRestrictScalars.{v} hf).Faithful :=
  Functor.Faithful.of_comp_iso (f.finiteModulesRestrictScalarsCompιIso hf)

/-- Restriction of scalars along a surjective ring homomorphism is full on finitely generated
modules. -/
theorem full_finiteModulesRestrictScalars (hs : Function.Surjective f) :
    (f.finiteModulesRestrictScalars.{v} hf).Full :=
  have := f.full_restrictScalars.{v} hs
  Functor.Full.of_comp_faithful_iso (f.finiteModulesRestrictScalarsCompιIso hf)

/-- Over noetherian rings, restriction of scalars on finitely generated modules preserves finite
limits. -/
instance [IsNoetherianRing R] [IsNoetherianRing S] :
    PreservesFiniteLimits (f.finiteModulesRestrictScalars.{v} hf) :=
  have := preservesFiniteLimits_of_natIso (f.finiteModulesRestrictScalarsCompιIso.{v} hf).symm
  preservesFiniteLimits_of_reflects_of_preserves _ (ModuleCat.isFG R).ι

/-- Restriction of scalars on finitely generated modules preserves finite colimits. -/
instance : PreservesFiniteColimits (f.finiteModulesRestrictScalars.{v} hf) :=
  have := preservesFiniteColimits_of_natIso (f.finiteModulesRestrictScalarsCompιIso.{v} hf).symm
  preservesFiniteColimits_of_reflects_of_preserves _ (ModuleCat.isFG R).ι

/-- Along a surjective ring homomorphism `f : R →+* S`, a finitely generated `R`-module comes from a
finitely generated `S`-module exactly when it is annihilated by the kernel of `f`. -/
theorem essImage_finiteModulesRestrictScalars_iff (hs : Function.Surjective f)
    (M : FGModuleCat.{v} R) : (f.finiteModulesRestrictScalars.{v} hf).essImage M ↔
      Module.IsTorsionBySet R M (RingHom.ker f : Set R) := by
  let c := f.finiteModulesRestrictScalarsCompιIso.{v} hf
  have h : (ModuleCat.restrictScalars f).essImage M.obj ↔
      Module.IsTorsionBySet R M (RingHom.ker f : Set R) :=
    iff_of_eq (congrFun (f.essImage_restrictScalars hs) M.obj)
  rw [← h]
  refine ⟨fun ⟨N, ⟨e⟩⟩ ↦ ⟨_, ⟨(c.app N).symm ≪≫ (ModuleCat.isFG R).ι.mapIso e⟩⟩, fun ⟨N, ⟨e⟩⟩ ↦ ?_⟩
  have hN := (f.isFG_restrictScalars_iff hs N).mp ((ModuleCat.isFG R).prop_of_iso e.symm M.property)
  exact ⟨⟨N, hN⟩, ⟨(ModuleCat.isFG R).ι.preimageIso (c.app ⟨N, hN⟩ ≪≫ e)⟩⟩

/-- The essential image of restriction of scalars along a surjective ring homomorphism is closed
under submodules. -/
theorem isClosedUnderSubobjects_essImage_finiteModulesRestrictScalars
    (hs : Function.Surjective f) :
    (f.finiteModulesRestrictScalars.{v} hf).essImage.IsClosedUnderSubobjects where
  prop_of_mono g _ hN := by
    rw [f.essImage_finiteModulesRestrictScalars_iff hf hs] at hN ⊢
    exact (Ideal.isClosedUnderSubobjects_isTorsionBySet _).prop_of_mono
      ((ModuleCat.isFG R).ι.map g) hN

/-- The essential image of restriction of scalars along a surjective ring homomorphism is closed
under quotients. -/
theorem isClosedUnderQuotients_essImage_finiteModulesRestrictScalars
    (hs : Function.Surjective f) :
    (f.finiteModulesRestrictScalars.{v} hf).essImage.IsClosedUnderQuotients where
  prop_of_epi g _ hN := by
    rw [f.essImage_finiteModulesRestrictScalars_iff hf hs] at hN ⊢
    exact (Ideal.isClosedUnderQuotients_isTorsionBySet _).prop_of_epi
      ((ModuleCat.isFG R).ι.map g) hN

/-- **Filtration by powers of an ideal.** Let `f : R →+* S` be surjective. A finitely generated
`R`-module has a finite flag whose factors come from finitely generated `S`-modules exactly when it
is killed by some power of the kernel of `f`. -/
theorem hasFiniteFlag_essImage_finiteModulesRestrictScalars_iff [IsNoetherianRing R]
    (hs : Function.Surjective f) (M : FGModuleCat.{v} R) :
    (abelian (FGModuleCat.{v} R)).hasFiniteFlag (f.finiteModulesRestrictScalars.{v} hf).essImage M ↔
      FGModuleCat.isPowTorsion (RingHom.ker f) M := by
  constructor
  · intro h
    refine h.induction_on (motive := fun M ↦ FGModuleCat.isPowTorsion (RingHom.ker f) M) ?_ ?_
    · intro Z hZ
      have := FGModuleCat.isZero_iff_subsingleton.mp hZ
      exact ⟨0, Subsingleton.elim _ _⟩
    · rintro T hT ⟨n, hn⟩ hT₃
      rw [f.essImage_finiteModulesRestrictScalars_iff hf hs] at hT₃
      have hT := (shortExact_map_isFG_ι_iff R).mpr ((abelian_conflation _).mp hT)
      have hexact : Function.Exact T.f.hom.hom T.g.hom.hom :=
        (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hT.exact
      have hle : RingHom.ker f • (⊤ : Submodule R T.X₂) ≤ LinearMap.range T.f.hom.hom :=
        Submodule.smul_le.mpr fun r hr m _ ↦ (hexact _).mp <|
          (map_smul _ r m).trans (hT₃ (a := ⟨r, hr⟩))
      refine ⟨n + 1, eq_bot_iff.mpr ?_⟩
      rw [Submodule.pow_succ, Submodule.mul_smul]
      refine (smul_mono_right _ hle).trans ?_
      rw [LinearMap.range_eq_map, ← Submodule.map_smul'', hn, Submodule.map_bot]
  · rintro ⟨n, hn⟩
    induction n generalizing M with
    | zero =>
      refine ObjectProperty.prop_of_isZero _ (FGModuleCat.isZero_iff_subsingleton.mpr ?_)
      rw [Submodule.pow_zero, Submodule.one_smul] at hn
      exact (Submodule.subsingleton_iff R).mp (subsingleton_of_bot_eq_top hn.symm)
    | succ n ih =>
      let N : Submodule R M := RingHom.ker f • ⊤
      refine ObjectProperty.prop_X₂_of_shortExact _
        (FGModuleCat.shortExact_quotientShortComplex M N) (ih _ ?_) (le_hasFiniteFlag _ _ _ ?_)
      · rw [Submodule.pow_succ, Submodule.mul_smul] at hn
        apply Submodule.map_injective_of_injective N.injective_subtype
        rwa [Submodule.map_smul'', Submodule.map_subtype_top, Submodule.map_bot]
      · rw [f.essImage_finiteModulesRestrictScalars_iff hf hs]
        exact (Module.isTorsionBySet_quotient_iff N _).mpr fun x r hr ↦
          Submodule.smul_mem_smul hr Submodule.mem_top

/-- **Dévissage for `G₀`.** Let `f : R →+* S` be a surjective ring homomorphism with nilpotent
kernel, and `R` noetherian. Then restriction of scalars `G₀(mod S) → G₀(mod R)` is bijective. In
particular `G₀(mod R/I) ≃ G₀(mod R)` for a nilpotent two-sided ideal `I`. -/
theorem finiteModulesK0Restrict_bijective [IsNoetherianRing R] (hs : Function.Surjective f)
    (hker : IsNilpotent (RingHom.ker f)) :
    Function.Bijective (f.finiteModulesK0Restrict hf) := by
  have := isNoetherianRing_of_surjective R S f hs
  have := f.full_finiteModulesRestrictScalars.{u} hf hs
  have h := AbelianK0.map_bijective_of_hasFiniteFlag.{u, u} (f.finiteModulesRestrictScalars.{u} hf)
    fun M ↦ (f.hasFiniteFlag_essImage_finiteModulesRestrictScalars_iff hf hs M).mpr
      (FGModuleCat.isPowTorsion_of_isNilpotent hker M)
  let eR := finiteModulesK0EquivAbelianK0 R
  let eS := finiteModulesK0EquivAbelianK0 S
  have hc : eR.toAddMonoidHom.comp (f.finiteModulesK0Restrict hf) =
      (AbelianK0.map (f.finiteModulesRestrictScalars hf)).comp eS.toAddMonoidHom :=
    ExactK0.hom_ext fun M ↦ by simp [eR, eS]
  refine (Function.Bijective.of_comp_iff' eR.bijective _).mp ?_
  rw [show eR ∘ f.finiteModulesK0Restrict hf = AbelianK0.map _ ∘ eS from
    funext (DFunLike.congr_fun hc)]
  exact h.comp eS.bijective

/-- **The dévissage isomorphism** `G₀(mod S) ≃+ G₀(mod R)` of a surjective ring homomorphism
`f : R →+* S` with nilpotent kernel, for `R` noetherian. -/
noncomputable def finiteModulesK0DevissageEquiv [IsNoetherianRing R] (hs : Function.Surjective f)
    (hker : IsNilpotent (RingHom.ker f)) :
    ExactK0.{u} (finiteModulesExactStructure S) ≃+ ExactK0.{u} (finiteModulesExactStructure R) :=
  .ofBijective _ (f.finiteModulesK0Restrict_bijective hf hs hker)

@[simp]
theorem finiteModulesK0DevissageEquiv_apply [IsNoetherianRing R] (hs : Function.Surjective f)
    (hker : IsNilpotent (RingHom.ker f)) (x : ExactK0.{u} (finiteModulesExactStructure S)) :
    f.finiteModulesK0DevissageEquiv hf hs hker x = f.finiteModulesK0Restrict hf x :=
  (rfl)

@[simp]
theorem finiteModulesK0DevissageEquiv_symm_of_restrictScalars [IsNoetherianRing R]
    (hs : Function.Surjective f) (hker : IsNilpotent (RingHom.ker f)) (M : FGModuleCat.{u} S) :
    (f.finiteModulesK0DevissageEquiv hf hs hker).symm
      (ExactK0.of ((f.finiteModulesRestrictScalars hf).obj M)) = ExactK0.of M := by
  rw [AddEquiv.symm_apply_eq, finiteModulesK0DevissageEquiv_apply, finiteModulesK0Restrict_of]

/-- The restriction of scalars of an `S`-module along `f : R →+* S` is killed by the kernel of `f`,
and so by a power of it. -/
theorem isPowTorsion_finiteModulesRestrictScalars_obj (M : FGModuleCat.{v} S) :
    FGModuleCat.isPowTorsion (RingHom.ker f) ((f.finiteModulesRestrictScalars hf).obj M) := by
  have hM := f.isTorsionBySet_ker_of_essImage_restrictScalars
    ⟨M.obj, ⟨((f.finiteModulesRestrictScalarsCompιIso hf).app M).symm⟩⟩
  refine ⟨1, eq_bot_iff.mpr ?_⟩
  rw [Submodule.pow_one, Submodule.smul_le]
  exact fun r hr m _ ↦ hM (x := m) (a := ⟨r, hr⟩)

end RingHom

namespace FGModuleCat

variable {R : Type u} [Ring R] [IsNoetherianRing R] (I : Ideal R) [I.IsTwoSided]

/-- Over a noetherian ring, the finitely generated modules killed by a power of a two-sided ideal
form a Serre class. -/
instance : (isPowTorsion.{u, v} I).IsSerreClass := by
  let f := Ideal.Quotient.mk I
  have hs : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hf : letI := f.toModule; Module.Finite R (R ⧸ I) :=
    (f.finite_restrictScalars_iff hs (.of _ (R ⧸ I))).mpr inferInstance
  have := f.isClosedUnderSubobjects_essImage_finiteModulesRestrictScalars.{u, v} hf hs
  have := f.isClosedUnderQuotients_essImage_finiteModulesRestrictScalars.{u, v} hf hs
  have h : isPowTorsion.{u, v} I =
      (abelian _).hasFiniteFlag (f.finiteModulesRestrictScalars hf).essImage := by
    ext M
    rw [f.hasFiniteFlag_essImage_finiteModulesRestrictScalars_iff hf hs, Ideal.mk_ker]
  rw [h]
  infer_instance

end FGModuleCat

namespace RingHom

variable {R S : Type u} [Ring R] [Ring S] [IsNoetherianRing R] (f : R →+* S)
  (hf : letI := f.toModule; Module.Finite R S) (hs : Function.Surjective f)

/-- **Dévissage with supports.** Let `f : R →+* S` be a surjective ring homomorphism, and `R`
noetherian. Restriction of scalars induces an isomorphism from `G₀(mod S)` to the `K₀` of the
abelian category of finitely generated `R`-modules killed by some power of the kernel of `f`. -/
noncomputable def finiteModulesK0PowTorsionEquiv :
    ExactK0.{u} (finiteModulesExactStructure S) ≃+
      AbelianK0.{u} (FGModuleCat.isPowTorsion.{u, u} (RingHom.ker f)).FullSubcategory :=
  have := isNoetherianRing_of_surjective R S f hs
  have := f.full_finiteModulesRestrictScalars.{u} hf hs
  (finiteModulesK0EquivAbelianK0 S).trans <|
    AbelianK0.devissageEquivFullSubcategory (f.finiteModulesRestrictScalars.{u} hf) _
      (f.isPowTorsion_finiteModulesRestrictScalars_obj hf)
      fun M ↦ (f.hasFiniteFlag_essImage_finiteModulesRestrictScalars_iff hf hs M).mpr

@[simp]
theorem finiteModulesK0PowTorsionEquiv_of (M : FGModuleCat.{u} S) :
    f.finiteModulesK0PowTorsionEquiv hf hs (ExactK0.of M) =
      AbelianK0.of ⟨(f.finiteModulesRestrictScalars hf).obj M,
        f.isPowTorsion_finiteModulesRestrictScalars_obj hf M⟩ := by
  have := isNoetherianRing_of_surjective R S f hs
  rw [finiteModulesK0PowTorsionEquiv, AddEquiv.trans_apply, finiteModulesK0EquivAbelianK0_of,
    AbelianK0.devissageEquivFullSubcategory_of]
  -- The lift of a functor to a full subcategory has these objects by definition.
  rfl

@[simp]
theorem finiteModulesK0PowTorsionEquiv_symm_of_restrictScalars (M : FGModuleCat.{u} S) :
    (f.finiteModulesK0PowTorsionEquiv hf hs).symm
      (AbelianK0.of ⟨(f.finiteModulesRestrictScalars hf).obj M,
        f.isPowTorsion_finiteModulesRestrictScalars_obj hf M⟩) = ExactK0.of M := by
  rw [AddEquiv.symm_apply_eq, finiteModulesK0PowTorsionEquiv_of]

end RingHom
