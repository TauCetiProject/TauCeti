/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Exact
public import TauCeti.Algebra.Category.FGModuleCat.Quotient
public import TauCeti.Algebra.Category.FGModuleCat.Zero
public import TauCeti.Algebra.Category.ModuleCat.Annihilated
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.CategoryTheory.Abelian.SerreClass.FiniteFlag

/-!
# Finitely generated modules killed by a power of an ideal

Let `f : R →+* S` be a surjective ring homomorphism with kernel `I`. Restriction of scalars
identifies the finitely generated `S`-modules with the finitely generated `R`-modules annihilated by
`I`. Let `R` be noetherian. If a power `Iⁿ` kills a finitely generated `R`-module `M`, then the
factors of the filtration `M ⊇ I M ⊇ I² M ⊇ ⋯ ⊇ Iⁿ M = 0` are annihilated by `I`. So the finitely
generated modules killed by a power of `I` are those with a finite filtration whose factors come
from `S`, and they form a Serre class. For commutative `R` they are the finitely generated modules
supported on the closed subset `V(I)`.

No commutativity is assumed, and the modules annihilated by `I` need not be closed under extensions.

## Main definitions

* `FGModuleCat.isPowTorsion`: the finitely generated modules killed by a power of an ideal. Over a
  noetherian ring they form a Serre class if the ideal is two-sided.

## Main results

* `RingHom.essImage_finiteModulesRestrictScalars_iff`: the finitely generated `R`-modules that come
  from `S` are those annihilated by the kernel.
* `RingHom.hasFiniteFlag_essImage_finiteModulesRestrictScalars_iff`: the finitely generated
  `R`-modules with a finite filtration with factors from `S` are those killed by a power of the
  kernel.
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

namespace RingHom

variable {R S : Type u} [Ring R] [Ring S] (f : R →+* S)

/-- Along a surjective ring homomorphism `f : R →+* S`, a finitely generated `R`-module comes from a
finitely generated `S`-module exactly when it is annihilated by the kernel of `f`. -/
theorem essImage_finiteModulesRestrictScalars_iff (hs : Function.Surjective f)
    (M : FGModuleCat.{v} R) :
    (f.finiteModulesRestrictScalars.{v} (f.finite_toModule_of_surjective hs)).essImage M ↔
      Module.IsTorsionBySet R M (RingHom.ker f : Set R) := by
  let c := f.finiteModulesRestrictScalarsCompιIso.{v} (f.finite_toModule_of_surjective hs)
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
    (f.finiteModulesRestrictScalars.{v}
      (f.finite_toModule_of_surjective hs)).essImage.IsClosedUnderSubobjects where
  prop_of_mono g _ hN := by
    rw [f.essImage_finiteModulesRestrictScalars_iff hs] at hN ⊢
    exact (Ideal.isClosedUnderSubobjects_isTorsionBySet _).prop_of_mono
      ((ModuleCat.isFG R).ι.map g) hN

/-- The essential image of restriction of scalars along a surjective ring homomorphism is closed
under quotients. -/
theorem isClosedUnderQuotients_essImage_finiteModulesRestrictScalars
    (hs : Function.Surjective f) :
    (f.finiteModulesRestrictScalars.{v}
      (f.finite_toModule_of_surjective hs)).essImage.IsClosedUnderQuotients where
  prop_of_epi g _ hN := by
    rw [f.essImage_finiteModulesRestrictScalars_iff hs] at hN ⊢
    exact (Ideal.isClosedUnderQuotients_isTorsionBySet _).prop_of_epi
      ((ModuleCat.isFG R).ι.map g) hN

/-- **Filtration by powers of an ideal.** Let `f : R →+* S` be surjective. A finitely generated
`R`-module has a finite flag whose factors come from finitely generated `S`-modules exactly when it
is killed by some power of the kernel of `f`. -/
theorem hasFiniteFlag_essImage_finiteModulesRestrictScalars_iff [IsNoetherianRing R]
    (hs : Function.Surjective f) (M : FGModuleCat.{v} R) :
    (abelian (FGModuleCat.{v} R)).hasFiniteFlag
        (f.finiteModulesRestrictScalars.{v} (f.finite_toModule_of_surjective hs)).essImage M ↔
      FGModuleCat.isPowTorsion (RingHom.ker f) M := by
  constructor
  · intro h
    refine h.induction_on (motive := fun M ↦ FGModuleCat.isPowTorsion (RingHom.ker f) M) ?_ ?_
    · intro Z hZ
      have := FGModuleCat.isZero_iff_subsingleton.mp hZ
      exact ⟨0, Subsingleton.elim _ _⟩
    · rintro T hT ⟨n, hn⟩ hT₃
      rw [f.essImage_finiteModulesRestrictScalars_iff hs] at hT₃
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
      · rw [f.essImage_finiteModulesRestrictScalars_iff hs]
        exact (Module.isTorsionBySet_quotient_iff N _).mpr fun x r hr ↦
          Submodule.smul_mem_smul hr Submodule.mem_top

/-- The restriction of scalars of an `S`-module along `f : R →+* S` is killed by the kernel of `f`,
and so by a power of it. -/
theorem isPowTorsion_finiteModulesRestrictScalars_obj
    (hf : letI := f.toModule; Module.Finite R S) (M : FGModuleCat.{v} S) :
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
  have := f.isClosedUnderSubobjects_essImage_finiteModulesRestrictScalars.{u, v} hs
  have := f.isClosedUnderQuotients_essImage_finiteModulesRestrictScalars.{u, v} hs
  have h : isPowTorsion.{u, v} I =
      (abelian _).hasFiniteFlag
        (f.finiteModulesRestrictScalars (f.finite_toModule_of_surjective hs)).essImage := by
    ext M
    rw [f.hasFiniteFlag_essImage_finiteModulesRestrictScalars_iff hs, Ideal.mk_ker]
  rw [h]
  infer_instance

end FGModuleCat
