/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.Algebra.Category.Grp.FunctorTensor
public import TauCeti.Algebra.Category.Grp.KummerSequence
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

import Mathlib.Algebra.Module.ZMod
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed.RootsOfUnity
import TauCeti.RingTheory.RootsOfUnity.Rat

/-!
# Tensoring torsion functors with a cyclotomic section of the Tate module

For any functor `T : C ⥤ AddCommGrpCat.{w}` and any compatible family of global sections
`ε : ∀ c, T.obj c`, `CategoryTheory.tensorSectionNatTrans ε hε` is the natural transformation
`S ↦ (s ↦ s ⊗ₜ[ℤ] ε c)` from `𝟭` to `(objectwiseTensor C).flip.obj T`.

For `ι : C ⥤ CommRingCat.{w}`, `T = (ι ⋙ CommRingCat.additiveUnits).tateFunctor`, and a compatible
family `ε c : Multiplicative ℚ →* (ι.obj c)ˣ` whose value at `(n : ℚ)⁻¹` is a root of `Φ_n`:

* `CategoryTheory.tateSectionOfCyclotomic`: packages `ε` as a compatible section of `T`.
* `CategoryTheory.injective_tensorSection_app`: if `S.obj c` is killed by `n` and `ι.obj c` maps
  to a domain `K` with `(n : K) ≠ 0`, then `s ↦ s ⊗ₜ[ℤ] ε c` is injective at `c`.
* `CategoryTheory.exists_notMem_mem_range_tensorSection`: Zariski-local surjectivity at any
  prime ideal `m` of `ι.obj c` whose localization is a domain with `n ≠ 0`.
* `CategoryTheory.exists_cyclotomicTateSection`: constructs `ε` from an absolutely integrally
  closed base ring `A` and a natural transformation `(Functor.const C).obj A ⟶ ι`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/ProjectiveLine/ChernClass.lean` (`New.Variety.tateGen`,
`New.Variety.isCohomEquiv_tensorPoint_tateGen`).
-/

public section

open CategoryTheory TensorProduct Multiplicative

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Given a compatible family of global sections `ε c ∈ T.obj c` of `T : C ⥤ AddCommGrpCat.{w}`,
the natural transformation `S ↦ (s ↦ s ⊗ₜ[ℤ] ε c)` from `𝟭` to `(objectwiseTensor C).flip.obj T`. -/
@[expose] noncomputable def tensorSectionNatTrans {T : C ⥤ AddCommGrpCat.{w}}
    (ε : ∀ c : C, T.obj c) (hε : ∀ {c d : C} (f : c ⟶ d), T.map f (ε c) = ε d) :
    𝟭 (C ⥤ AddCommGrpCat.{w}) ⟶ (objectwiseTensor C).flip.obj T where
  app S :=
    { app c := AddCommGrpCat.ofHom
        ((TensorProduct.mk ℤ (S.obj c) (T.obj c)).flip (ε c)).toAddMonoidHom
      naturality _ _ f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun s ↦
        (congrArg ((S.map f s) ⊗ₜ[ℤ] ·) (hε f)).symm }
  naturality _ _ _ := NatTrans.ext <| funext fun _ ↦ AddCommGrpCat.hom_ext <|
    AddMonoidHom.ext fun _ ↦ rfl

/-- Evaluation of `tensorSectionNatTrans` on an element `s : S.obj c`. -/
theorem tensorSectionNatTrans_app_app_apply {T : C ⥤ AddCommGrpCat.{w}}
    (ε : ∀ c : C, T.obj c) (hε : ∀ {c d : C} (f : c ⟶ d), T.map f (ε c) = ε d)
    (S : C ⥤ AddCommGrpCat.{w}) (c : C) (s : S.obj c) :
    ((tensorSectionNatTrans ε hε).app S).app c s = (s ⊗ₜ[ℤ] ε c : S.obj c ⊗[ℤ] T.obj c) :=
  rfl

section CyclotomicTate

variable (ι : C ⥤ CommRingCat.{w}) {n : ℕ}
  (ε : ∀ c : C, Multiplicative ℚ →* (ι.obj c)ˣ)
  (hε_nat : ∀ {c d : C} (f : c ⟶ d),
    (Units.map (ι.map f).hom.toMonoidHom).comp (ε c) = ε d)
  (hε_root : ∀ c : C,
    (Polynomial.cyclotomic n (ι.obj c)).IsRoot ((ε c) (ofAdd (n : ℚ)⁻¹) : ι.obj c))

/-- A compatible family of cyclotomic systems of roots of unity in `ι` yields a section of the
integral Tate module functor `(ι ⋙ CommRingCat.additiveUnits).tateFunctor`. -/
def tateSectionOfCyclotomic (c : C) : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c :=
  ⟨(ε c).toAdditive, AddMonoidHom.mem_ker.mpr <|
    congrArg Additive.ofMul (TauCeti.apply_ofAdd_one_eq_one_of_isRoot_cyclotomic (hε_root c))⟩

include hε_nat in
theorem tateSectionOfCyclotomic_naturality {c d : C} (f : c ⟶ d) :
    (ι ⋙ CommRingCat.additiveUnits).tateFunctor.map f
      (tateSectionOfCyclotomic ι ε hε_root c) = tateSectionOfCyclotomic ι ε hε_root d :=
  Subtype.ext <| AddMonoidHom.ext fun q ↦
    congrArg (fun g : Multiplicative ℚ →* (ι.obj d)ˣ ↦ Additive.ofMul (g (ofAdd q))) (hε_nat f)

/-- If `S.obj c` is killed by `n` and `ι.obj c` admits a ring homomorphism `ψ` to a domain `K` with
`(n : K) ≠ 0`, then `s ↦ s ⊗ₜ[ℤ] ε c` is injective at `c`. -/
theorem injective_tensorSection_app {S : C ⥤ AddCommGrpCat.{w}} {c : C}
    (hS : ∀ s : S.obj c, n • s = 0) {K : Type*} [CommRing K] [IsDomain K] [NeZero (n : K)]
    (ψ : ι.obj c →+* K) :
    Function.Injective (((tensorSectionNatTrans (tateSectionOfCyclotomic ι ε hε_root)
      (tateSectionOfCyclotomic_naturality ι ε hε_nat hε_root)).app S).app c) := by
  have : NeZero n := ⟨fun h ↦ NeZero.ne (n : K) (by simp [h])⟩
  let : Module (ZMod n) (S.obj c) := AddCommGroup.zmodModule hS
  let logMap : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c →+ ZMod n :=
    (ψ.ratRootLog (ε c) (hε_root c)).comp
      (AddMonoidHom.mk' (fun χ ↦ Additive.ofMul ⟨χ.val.toMultiplicative,
        MonoidHom.mem_ker.mpr (congrArg Additive.toMul (AddMonoidHom.mem_ker.mp χ.property))⟩)
        fun _ _ ↦ rfl)
  let pairing : S.obj c →ₗ[ℤ]
      (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c →ₗ[ℤ] S.obj c :=
    (logMap.toIntLinearMap.smulRight (1 : S.obj c →ₗ[ℤ] S.obj c)).flip
  refine Function.LeftInverse.injective (g := TensorProduct.lift pairing) fun s ↦ ?_
  have hself : logMap (tateSectionOfCyclotomic ι ε hε_root c) = 1 :=
    ψ.ratRootLog_self (ε c) (hε_root c)
  rw [tensorSectionNatTrans_app_app_apply, TensorProduct.lift.tmul]
  simp [pairing, hself]

/-- Zariski-local surjectivity of `S ⟶ S ⊗ 𝕋` along `ε`: if `S` is killed by `n` and `m` is a
prime ideal of `ι.obj c` whose localization is a domain with `n ≠ 0`, then every element `x` of
`(S ⊗ 𝕋).obj c` lands in the image of `S ⟶ S ⊗ 𝕋` along every morphism inverting some `a ∉ m`. -/
theorem exists_notMem_mem_range_tensorSection {S : C ⥤ AddCommGrpCat.{w}}
    (hS : ∀ (d : C) (s : S.obj d), n • s = 0) {c : C}
    (x : (((objectwiseTensor C).obj S).obj (ι ⋙ CommRingCat.additiveUnits).tateFunctor).obj c)
    (m : Ideal (ι.obj c)) [hm : m.IsPrime]
    [IsDomain (Localization.AtPrime m)] [NeZero (n : Localization.AtPrime m)] :
    ∃ a ∉ m, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map f a) →
      (((objectwiseTensor C).obj S).obj (ι ⋙ CommRingCat.additiveUnits).tateFunctor).map f x ∈
        Set.range (((tensorSectionNatTrans (tateSectionOfCyclotomic ι ε hε_root)
          (tateSectionOfCyclotomic_naturality ι ε hε_nat hε_root)).app S).app d) := by
  induction x using TensorProduct.inductionOn with
  | tmul s t =>
    let tM : Multiplicative ℚ →* (ι.obj c)ˣ := t.val.toMultiplicative
    have ht₁ : tM (ofAdd 1) = 1 := congrArg Additive.toMul (AddMonoidHom.mem_ker.mp t.property)
    obtain ⟨i, a, ha, hpow⟩ := m.primeCompl.exists_mem_submonoid_and_exists_pow_eq (hε_root c) ht₁
    refine ⟨a, ha, fun d f hfa ↦ ?_⟩
    obtain ⟨τ, hτ₁, hτ_pow⟩ := hpow (ι.map f).hom hfa
    let τ' : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj d :=
      ⟨τ.toAdditive, AddMonoidHom.mem_ker.mpr (congrArg Additive.ofMul hτ₁)⟩
    have hdiff : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.map f
        (t - i • tateSectionOfCyclotomic ι ε hε_root c) = n • τ' := by
      rw [map_sub, map_zsmul]
      refine Subtype.ext <| AddMonoidHom.ext fun q ↦ ?_
      have hq : Additive.ofMul
            (((Units.map (ι.map f).hom.toMonoidHom).comp (tM * (ε c ^ i)⁻¹)) (ofAdd q)) =
          Additive.ofMul ((τ ^ n) (ofAdd q)) :=
        congrArg (fun g : Multiplicative ℚ →* (ι.obj d)ˣ ↦ Additive.ofMul (g (ofAdd q)))
          hτ_pow.symm
      simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply,
        MonoidHom.zpow_apply, MonoidHom.pow_apply, map_mul, map_inv, map_zpow, ofMul_mul,
        ofMul_inv, ofMul_zpow, ofMul_pow, ← sub_eq_add_neg] at hq
      exact hq
    refine ⟨i • S.map f s, ?_⟩
    have hsub : (i • S.map f s) ⊗ₜ[ℤ] tateSectionOfCyclotomic ι ε hε_root d =
        S.map f s ⊗ₜ[ℤ] ((ι ⋙ CommRingCat.additiveUnits).tateFunctor.map f t) := by
      rw [← sub_eq_zero, TensorProduct.smul_tmul,
        ← tateSectionOfCyclotomic_naturality ι ε hε_nat hε_root f, ← map_zsmul,
        ← TensorProduct.tmul_sub, ← neg_sub, TensorProduct.tmul_neg, neg_eq_zero, ← map_sub,
        hdiff, ← TensorProduct.smul_tmul, hS d, TensorProduct.zero_tmul]
    exact hsub
  | add x y ihx ihy =>
    obtain ⟨a, ha, hax⟩ := ihx
    obtain ⟨b, hb, hby⟩ := ihy
    refine ⟨a * b, fun h ↦ (hm.mem_or_mem h).elim ha hb, fun d f hfab ↦ ?_⟩
    rw [map_mul] at hfab
    obtain ⟨sx, hsx⟩ := hax d f (isUnit_of_mul_isUnit_left hfab)
    obtain ⟨sy, hsy⟩ := hby d f (isUnit_of_mul_isUnit_right hfab)
    exact ⟨sx + sy,
      (map_add _ sx sy).trans ((congrArg₂ (· + ·) hsx hsy).trans (map_add _ x y).symm)⟩

end CyclotomicTate

/-- Over an absolutely integrally closed ring `A`, every functor `ι : C ⥤ CommRingCat.{w}` with
a natural transformation `(Functor.const C).obj A ⟶ ι` admits a compatible family of cyclotomic
systems of roots of unity of order `n ≠ 0`. -/
theorem exists_cyclotomicTateSection {A : CommRingCat.{w}} [TauCeti.IsAbsolutelyIntegrallyClosed A]
    {ι : C ⥤ CommRingCat.{w}} (α : (Functor.const C).obj A ⟶ ι) {n : ℕ} (hn : n ≠ 0) :
    ∃ ε : ∀ c : C, Multiplicative ℚ →* (ι.obj c)ˣ,
      (∀ {c d : C} (f : c ⟶ d),
        (Units.map (ι.map f).hom.toMonoidHom).comp (ε c) = ε d) ∧
      (∀ c : C,
        (Polynomial.cyclotomic n (ι.obj c)).IsRoot ((ε c) (ofAdd (n : ℚ)⁻¹) : ι.obj c)) := by
  obtain ⟨χ, -, hχ⟩ :=
    TauCeti.IsAbsolutelyIntegrallyClosed.exists_monoidHom_rat_isRoot_cyclotomic (A := A) hn
  refine ⟨fun c ↦ (Units.map (α.app c).hom.toMonoidHom).comp χ, ?_, ?_⟩
  · intro c d f
    ext q
    have hnat : (α.app c ≫ ι.map f) = α.app d := by simpa using (α.naturality f).symm
    exact congrArg (fun g : A ⟶ ι.obj d ↦ (g (χ (ofAdd q) : A) : ι.obj d)) hnat
  · intro c
    simpa [Polynomial.map_cyclotomic] using hχ.map (α.app c).hom

end CategoryTheory
