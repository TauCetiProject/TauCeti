/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import TauCeti.Algebra.Category.FGModuleCat.Zero
public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.Exact.Abelian

/-!
# Exactness for finitely generated modules

Over any ring `R`, the middle term of a short exact sequence of `R`-modules with finitely
generated ends is finitely generated. Equivalently, `ModuleCat.isFG R` is closed under extensions
for the canonical exact structure of the abelian category `ModuleCat R`, which gives the instance
of Mathlib's `CategoryTheory.ObjectProperty.IsClosedUnderExtensions` for `ModuleCat.isFG R`.
Short exactness of a complex of finitely generated modules is moreover detected in all
modules: the complex is short exact if and only if its image under the inclusion into
`ModuleCat R` is.

## Main statements

* `TauCeti.isExtensionClosed_finiteModules`: `ModuleCat.isFG R` is extension closed.
* `TauCeti.shortExact_map_isFG_ι_iff`: over any ring, a short complex of
  finitely generated modules is short exact if and only if its image in all modules is.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe u v

variable (R : Type u) [Ring R]

/-- **The finitely generated modules are extension closed**: the middle term of a short exact
sequence with finitely generated ends is finitely generated. -/
theorem isExtensionClosed_finiteModules :
    (ExactStructure.abelian (ModuleCat.{v} R)).IsExtensionClosed (ModuleCat.isFG R) where
  prop_X₂ {S} hS h₁ h₃ := by
    rw [ExactStructure.abelian_conflation] at hS
    have : Module.Finite R S.X₁ := (ModuleCat.isFG_iff S.X₁).mp h₁
    have : Module.Finite R S.X₃ := (ModuleCat.isFG_iff S.X₃).mp h₃
    exact (ModuleCat.isFG_iff S.X₂).mpr <|
      Module.Finite.of_exact (f := S.f.hom) (g := S.g.hom)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact)
      hS.moduleCat_surjective_g

instance : (ModuleCat.isFG.{v} R).IsClosedUnderExtensions :=
  (ExactStructure.isExtensionClosed_abelian_iff _).1 (isExtensionClosed_finiteModules R)

/-- If the composite of two morphisms of finitely generated modules is zero, then
the second morphism sends every value of the first to zero. -/
private lemma apply_eq_zero_of_comp_eq_zero {X Y Z : FGModuleCat.{v} R}
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : f ≫ g = 0) (a : X) : g (f a) = 0 := by
  have h2 : (f ≫ g) a = 0 := by
    rw [h]
    -- The zero morphism applies definitionally as the zero function.
    rfl
  rwa [CategoryTheory.comp_apply] at h2

/-- The left homology data of a complex of finitely generated modules whose image in
all modules is short exact: the cycles are the range of `f` (a finitely generated
module, as a quotient of the source), the homology is zero, and the kernel universal
property is supplied by the identification of the range of `f` with the kernel of `g`
in all modules. -/
private def leftHomologyData_of_map_shortExact
    {C : ShortComplex (FGModuleCat.{v} R)}
    (h : (C.map (ModuleCat.isFG R).ι).ShortExact) : C.LeftHomologyData := by
  have hrk : LinearMap.range C.f.hom.hom = LinearMap.ker C.g.hom.hom :=
    h.exact.moduleCat_range_eq_ker
  let K : FGModuleCat.{v} R := FGModuleCat.of R (↥(LinearMap.range C.f.hom.hom))
  let iK : K ⟶ C.X₂ := FGModuleCat.ofHom (LinearMap.range C.f.hom.hom).subtype
  have : Mono iK :=
    ConcreteCategory.mono_of_injective iK (fun a b hab => Subtype.ext hab)
  have wiK : iK ≫ C.g = 0 := by
    ext ⟨y, hy⟩
    -- Definitional crossing: a morphism applies as its underlying linear map.
    change C.g y = 0
    exact LinearMap.mem_ker.mp (hrk ▸ hy)
  have hi : IsLimit (KernelFork.ofι iK wiK) :=
    KernelFork.IsLimit.ofι' iK wiK (fun {A} k hk => by
      have hfac : ∀ a : ↥A, k a ∈ LinearMap.range C.f.hom.hom := by
        intro a
        rw [hrk]
        exact LinearMap.mem_ker.mpr (apply_eq_zero_of_comp_eq_zero (R := R) hk a)
      exact ⟨FGModuleCat.ofHom (k.hom.hom.codRestrict _ hfac), by
        ext a
        rfl⟩)
  exact {
    K := K
    H := FGModuleCat.of R (↥(⊥ : Submodule R ↥C.X₂))
    i := iK
    π := 0
    wi := wiK
    hi := hi
    wπ := comp_zero
    hπ := by
      have hf' : Epi (hi.lift (KernelFork.ofι C.f C.zero)) := by
        apply ConcreteCategory.epi_of_surjective
        rintro ⟨y, hy⟩
        obtain ⟨a, ha⟩ := hy
        refine ⟨a, ?_⟩
        have hfac : (hi.lift (KernelFork.ofι C.f C.zero)) ≫ iK = C.f :=
          Fork.IsLimit.lift_ι hi
        have h5 : iK ((hi.lift (KernelFork.ofι C.f C.zero)) a) = C.f a := by
          rw [← CategoryTheory.comp_apply, hfac]
        apply Subtype.ext
        -- Definitional crossing: `iK` is the subtype inclusion.
        change iK ((hi.lift (KernelFork.ofι C.f C.zero)) a) = y
        rw [h5]
        exact ha
      exact CokernelCofork.IsColimit.ofEpiOfIsZero _ hf'
        (FGModuleCat.isZero_iff_subsingleton
          (M := FGModuleCat.of R (↥(⊥ : Submodule R ↥C.X₂))).mpr inferInstance) }

/-- The morphism induced by `g` on the quotient of `X₂` by the range of `f` is a
monomorphism, when the range of `f` is the kernel of `g`. -/
private lemma mono_desc_of_map_shortExact
    {C : ShortComplex (FGModuleCat.{v} R)}
    (hrk : LinearMap.range C.f.hom.hom = LinearMap.ker C.g.hom.hom)
    {Q : FGModuleCat.{v} R} {pQ : C.X₂ ⟶ Q} {wpQ : C.f ≫ pQ = 0}
    (hp : IsColimit (CokernelCofork.ofπ pQ wpQ)) :
    Mono (hp.desc (CokernelCofork.ofπ C.g C.zero)) := by
  apply ConcreteCategory.mono_of_injective
  intro z₁ z₂ hz
  have : Epi pQ := by
    constructor
    intro Z u v huv
    let s : CokernelCofork C.f :=
      CokernelCofork.ofπ (pQ ≫ u) (by
        rw [← CategoryTheory.Category.assoc, wpQ, Limits.zero_comp])
    have key : ∀ m : Q ⟶ Z, pQ ≫ m = pQ ≫ u → m = hp.desc s := fun m hm =>
      hp.uniq s m (by
        intro j
        cases j
        · -- Definitional crossing: the `zero` component of an `ofπ` cofork
          -- is the composite of `f` with its projection.
          change (C.f ≫ pQ) ≫ m = C.f ≫ (pQ ≫ u)
          rw [wpQ, Limits.zero_comp, ← CategoryTheory.Category.assoc, wpQ,
            Limits.zero_comp]
        · simp [s, hm])
    exact (key u rfl).trans (key v huv.symm).symm
  have hsurj : Function.Surjective pQ := (ModuleCat.epi_iff_surjective _).1
    ((forget₂ (FGModuleCat R) (ModuleCat R)).map_epi pQ)
  obtain ⟨x₁, rfl⟩ := hsurj z₁
  obtain ⟨x₂, rfl⟩ := hsurj z₂
  have hfac : pQ ≫ hp.desc (CokernelCofork.ofπ C.g C.zero) = C.g :=
    IsColimit.fac hp (CokernelCofork.ofπ C.g C.zero) WalkingParallelPair.one
  have e1 : hp.desc (CokernelCofork.ofπ C.g C.zero) (pQ x₁) = C.g x₁ := by
    rw [← CategoryTheory.comp_apply, hfac]
  have e2 : hp.desc (CokernelCofork.ofπ C.g C.zero) (pQ x₂) = C.g x₂ := by
    rw [← CategoryTheory.comp_apply, hfac]
  rw [e1, e2] at hz
  have hdiff : x₁ - x₂ ∈ LinearMap.range C.f.hom.hom := by
    rw [hrk]
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact hz
  have hzero : pQ (x₁ - x₂) = 0 := by
    obtain ⟨a, ha⟩ := hdiff
    have h4 : pQ (C.f a) = 0 := apply_eq_zero_of_comp_eq_zero (R := R) wpQ a
    rw [← ha]
    exact h4
  have h4 : pQ x₁ - pQ x₂ = 0 := by
    rw [← map_sub]
    exact hzero
  exact sub_eq_zero.mp h4

/-- The right homology data of a complex of finitely generated modules whose image
in all modules is short exact: the opcycles are `X₂` modulo the range of `f` (a
finitely generated module, as a quotient), the homology is zero, and the cokernel
universal property holds because any map out of `X₂` killing `f` factors through
the quotient by the range of `f` already in all modules. -/
private def rightHomologyData_of_map_shortExact
    {C : ShortComplex (FGModuleCat.{v} R)}
    (h : (C.map (ModuleCat.isFG R).ι).ShortExact) : C.RightHomologyData := by
  have hrk : LinearMap.range C.f.hom.hom = LinearMap.ker C.g.hom.hom :=
    h.exact.moduleCat_range_eq_ker
  let Q : FGModuleCat.{v} R := FGModuleCat.of R (↥C.X₂ ⧸ LinearMap.range C.f.hom.hom)
  let pQ : C.X₂ ⟶ Q := FGModuleCat.ofHom (LinearMap.range C.f.hom.hom).mkQ
  have hpQepi : Epi pQ := ConcreteCategory.epi_of_surjective pQ
    (fun z => Submodule.Quotient.mk_surjective _ z)
  have wpQ : C.f ≫ pQ = 0 := by
    ext x
    -- Definitional crossing: applying an `FGModuleCat` morphism to an element is
    -- definitionally applying its underlying linear map.
    change (LinearMap.range C.f.hom.hom).mkQ (C.f x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact LinearMap.mem_range_self _ _
  have hp : IsColimit (CokernelCofork.ofπ pQ wpQ) :=
    CokernelCofork.IsColimit.ofπ' pQ wpQ (fun {A} e he => by
      have hle : LinearMap.range C.f.hom.hom ≤ LinearMap.ker e.hom.hom := by
        intro y hy
        obtain ⟨a, rfl⟩ := hy
        -- Definitional crossing: membership in `LinearMap.ker e.hom.hom` unfolds
        -- definitionally to the underlying map applied to `C.f a` vanishing.
        change e (C.f a) = 0
        exact apply_eq_zero_of_comp_eq_zero (R := R) he a
      exact ⟨FGModuleCat.ofHom ((LinearMap.range C.f.hom.hom).liftQ e.hom.hom hle), by
        ext x
        rfl⟩)
  exact {
    Q := Q
    H := FGModuleCat.of R (↥(⊥ : Submodule R ↥C.X₂))
    p := pQ
    ι := 0
    wp := wpQ
    hp := hp
    wι := zero_comp
    hι := KernelFork.IsLimit.ofMonoOfIsZero _
      (mono_desc_of_map_shortExact (R := R) hrk hp)
      (FGModuleCat.isZero_iff_subsingleton
        (M := FGModuleCat.of R (↥(⊥ : Submodule R ↥C.X₂))).mpr inferInstance) }

/-- A complex of finitely generated modules whose image in all modules is short
exact is short exact. -/
private lemma shortExact_of_map_shortExact
    {C : ShortComplex (FGModuleCat.{v} R)}
    (h : (C.map (ModuleCat.isFG R).ι).ShortExact) : C.ShortExact := by
  let leftData := leftHomologyData_of_map_shortExact (R := R) h
  let rightData := rightHomologyData_of_map_shortExact (R := R) h
  let homData : C.HomologyData := {
    left := leftData
    right := rightData
    iso := Iso.refl _
    comm := by
      ext ⟨y, hy⟩
      symm
      -- Definitional crossing: the quotient morphism's application is
      -- definitionally `Submodule.mkQ` of the range applied to the element.
      change (LinearMap.range C.f.hom.hom).mkQ y = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hy }
  exact {
    exact := ⟨⟨homData, FGModuleCat.isZero_iff_subsingleton
        (M := FGModuleCat.of R (↥(⊥ : Submodule R ↥C.X₂))).mpr inferInstance⟩⟩
    mono_f := ConcreteCategory.mono_of_injective C.f h.moduleCat_injective_f
    epi_g := ConcreteCategory.epi_of_surjective C.g h.moduleCat_surjective_g }
/-- **Short exactness of a complex of finitely generated modules is detected in all
modules**: over any ring, a short complex of finitely generated modules is short
exact if and only if its image under the inclusion into all modules is short exact. -/
theorem shortExact_map_isFG_ι_iff {C : ShortComplex (FGModuleCat.{v} R)} :
    (C.map (ModuleCat.isFG R).ι).ShortExact ↔ C.ShortExact := by
  constructor
  · intro h
    exact shortExact_of_map_shortExact (R := R) h
  · intro hC
    have hex : Function.Exact (C.map (ModuleCat.isFG R).ι).f
        (C.map (ModuleCat.isFG R).ι).g := by
      intro x
      constructor
      · intro hx
        -- Definitional crossing (the one remaining one in this file): `hx`
        -- is about the mapped complex, whose `g` applies as `C.g` itself.
        have hx0 : C.g x = 0 := hx
        have := hC.exact.hasHomology
        let A : FGModuleCat.{v} R := FGModuleCat.of R (↥(Submodule.span R {x}))
        have : Module.Finite R (↥(Submodule.span R {x})) :=
          Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton x)
        let incl : A ⟶ C.X₂ := FGModuleCat.ofHom (Submodule.span R {x}).subtype
        have hcomp : incl ≫ C.g = 0 :=
          (FGModuleCat.span_singleton_subtype_comp_eq_zero_iff C.X₂ x C.g).2 hx0
        let cyc := C.liftCycles incl hcomp
        have : Epi C.toCycles := hC.exact.epi_toCycles
        have hsurj : Function.Surjective C.toCycles :=
          (ModuleCat.epi_iff_surjective _).1
            ((forget₂ (FGModuleCat R) (ModuleCat R)).map_epi C.toCycles)
        obtain ⟨y, hy⟩ := hsurj (cyc ⟨x, Submodule.mem_span_singleton_self x⟩)
        refine ⟨y, ?_⟩
        have h2 : C.iCycles (cyc ⟨x, Submodule.mem_span_singleton_self x⟩) = x := by
          rw [← CategoryTheory.comp_apply, C.liftCycles_i]
          -- `incl` is the subtype inclusion: it applies definitionally as the value.
          rfl
        have h1 : C.f y = C.iCycles (cyc ⟨x, Submodule.mem_span_singleton_self x⟩) := by
          have h3 : (C.toCycles ≫ C.iCycles) y = C.f y := by rw [C.toCycles_i]
          rw [CategoryTheory.comp_apply, hy] at h3
          exact h3.symm
        -- Definitional crossing: the mapped complex's `f` applies as `C.f`.
        change C.f y = x
        rw [h1, h2]
      · rintro ⟨y, rfl⟩
        -- Definitional crossing: the mapped complex's `g` applies as `C.g`.
        change C.g (C.f y) = 0
        exact apply_eq_zero_of_comp_eq_zero (R := R) C.zero y
    have : Mono C.f := hC.mono_f
    have : Epi C.g := hC.epi_g
    have hsurj : Function.Surjective C.g := (ModuleCat.epi_iff_surjective _).1
      ((forget₂ (FGModuleCat R) (ModuleCat R)).map_epi C.g)
    exact ModuleCat.shortComplex_shortExact _ hex
      (FGModuleCat.injective_of_mono C.f) hsurj

end TauCeti
